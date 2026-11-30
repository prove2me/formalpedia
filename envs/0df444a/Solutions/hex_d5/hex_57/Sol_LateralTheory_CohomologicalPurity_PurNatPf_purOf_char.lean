-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.PurNatPf.purOf_char
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:41:43.972159+00:00
-- url     : https://prove2.me/submissions/562a3946-5388-4cd7-b9d4-2eb4771b1728

import Definitions.hex_b9.hex_e0.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPurPf
import Definitions.hex_62.hex_85.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPurNatPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity
open LateralTheory.CohomologicalPurity.PurNatPf
open PurPf
namespace LateralTheory.CohomologicalPurity.PurNatPf
theorem _root_.solution {d : ℕ} {P : SP d} (t : Tube P) (q : ℕ) [NeZero q] (hq : IsUnit (q : Γ(P.X, ⊤))) (n i : ℤ)
    (x : Ht q (sch.obj P.Z) n i) (y : Hs q (opn P.U) (n + 2 * d) (i + d)) (e : Ht q t.E n i)
    (he : pull _ (pullback.fst t.π (sch.map P.ι)) (tw q i) n e = pull _ (pullback.snd t.π (sch.map P.ι)) (tw q i) n x)
    (hy : Hs.pull q (abvMap P.U t.π) _ _ y = Hs.act q (P := abv P.U t.π) e (Hs.pull q (abvMap P.U t.π) _ _ (fcl d q P))) :
    purOf t q hq n i x = y := by
  have he' : (AddEquiv.ofBijective _ ((t.ok q hq).1 i n)).symm
      (pull _ (pullback.snd t.π (sch.map P.ι)) (tw q i) n x) = e := by
    rw [AddEquiv.symm_apply_eq]; exact he.symm
  unfold purOf
  rw [he', AddEquiv.symm_apply_eq]
  exact hy.symm
end LateralTheory.CohomologicalPurity.PurNatPf
