-- Prove2me | solution 1 for ssc_d1_cached_recombination
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:01:25.71893+00:00
-- url     : https://prove2.me/submissions/a5a18433-4d2f-4fd6-9d92-ebc0802fd228

import Definitions.hex_69.hex_25.Def_SscGridCache
import Theorems.hex_41.hex_3f.Thm_ssc_d1_rational_recovery
namespace CachedRecombinationProof

private theorem getCell {X : Type} {n : ℕ} (f : Fin n → X) (i : Fin n) :
    (Vector.ofFn f).get i=f i := by change (Vector.ofFn f)[i.val]=_; simp

private theorem lookup {a : ℕ} {B : Ssc.D1.Grid a → Type} (value : (s : Ssc.D1.Grid a) → B s)
    (s : Ssc.D1.Grid a) (fallback : B s) :
    Ssc.D1.readGrid (Ssc.D1.tabulateGrid value) s fallback=value s := by
  let unpack := fun cell : Sigma B => if h : cell.1=s then h ▸ cell.2 else fallback
  change unpack ((Vector.ofFn (fun i : Fin (2^(a+1)) =>
    (⟨(i.val:Ssc.D1.Grid a),value (i.val:Ssc.D1.Grid a)⟩ : Sigma B))).get ⟨s.val,s.val_lt⟩)=value s
  rw [getCell]
  have atPoint (t : Ssc.D1.Grid a) (h : t=s) : unpack ⟨t,value t⟩=value s := by
    subst t
    simp [unpack]
  exact atPoint _ (ZMod.natCast_zmod_val s)

end CachedRecombinationProof

theorem solution {f : Polynomial ℤ} {d k : ℕ} {G : Ssc.D1.PortNetwork (Ssc.D1.integralTower f (k+1))}
    (P : Ssc.D1.CallPlacement G) (mon : f.Monic) (low : ∀ v, Vector (ZMod (2^v)) (d+1)) (p : ℕ)
    (child : ∀ H : Ssc.D1.PortNetwork (Ssc.D1.integralTower f (k+1)), H.edges<G.edges → (v : ℕ) → Ssc.D1.SampleBlock d k v) :
    P.listRecover mon low p child = P.blockRecover mon low p child := by
  unfold Ssc.D1.CallPlacement.listRecover Ssc.D1.CallPlacement.blockRecover
  simp only [CachedRecombinationProof.lookup,ssc_d1_rational_recovery]
