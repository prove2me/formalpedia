-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DisoHm.local_bij
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T02:45:52.685431+00:00
-- url     : https://prove2.me/submissions/be1930f1-3e74-43f8-a12c-5e6deb9d4c5c

import Mathlib
import Definitions.hex_c1.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmulMPull
import Definitions.hex_aa.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartLiftTensorCompatStatement
import Definitions.hex_95.hex_73.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemBiInf
import Theorems.hex_ef.hex_c0.Thm_GlobalTheory_CompanionTheory_DisoHm_dividedPowerFiltration_bot
import Theorems.hex_b3.hex_02.Thm_GlobalTheory_CompanionTheory_DisoHm_tfBase_ol
import Theorems.hex_bd.hex_8c.Thm_GlobalTheory_CompanionTheory_DisoHm_o_bij
import Theorems.hex_c7.hex_84.Thm_GlobalTheory_CompanionTheory_DisoHm_exists_sig
import Theorems.hex_7e.hex_b4.Thm_GlobalTheory_CompanionTheory_DisoHm_gQ_o
import Theorems.hex_e4.hex_d7.Thm_GlobalTheory_CompanionTheory_DisoHm_polyC_crit
import Theorems.hex_dd.hex_a2.Thm_GlobalTheory_CompanionTheory_DisoHm_sqLe_bij
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_d3.hex_91.Thm_GlobalTheory_T_chart_lift_tensor_compat
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Diso GlobalTheory.CompanionTheory.DisoHm
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DisoHm
variable {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of O)}
namespace GlobalTheory.CompanionTheory.DisoHm
theorem _root_.solution (hLoc : DH.LocCmpq) (hPA : DH.PolyAll) (hPT : KH.PolyTf) (hCA : DH.ChartAlg) (hCP : DH.ChartP)
    (hCG : DH.ChartGood) (h : OL l O) {W : X.Opens} {d : ℕ} (c : Coord q W d) (s : ℕ) (hd : d < s) (m : ℕ)
    (hQ : ∀ T, TO q l s {W} T → Good (l := l) T m)
    (hP : ∀ T, St (⊤ : ObjectProperty (Thick (Lm h q m))) {W} ((GF h (TO q l s {W}) m hQ).obj T)) (j : ℕ) :
    Function.Bijective ((gP h (TO q l s {W}) m hQ (St ⊤ {W}) hP).pull j) := by
  have hl0 : l ≠ 0 := (Fact.out : l.Prime).ne_zero
  have hnil : IsNilpotent ((l : ℕ) : Om l O m) := ⟨m, by
    rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {(l : O) ^ m})), ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _⟩
  obtain ⟨PL, hPL⟩ := hPA (pdm h m) l hl0 q (κm l O m) ⊤ (Or.inl rfl) {W}
  obtain ⟨PO, hPO⟩ := hPT (dividedPowersBot O) q (Ideal.Quotient.mk ⊥) l s {W}
  obtain ⟨cL, -, hcL⟩ := hCP (pdm h m) l hl0 hnil q (κm l O m) c
  obtain ⟨cO, e, hTF, hi, ht, hev⟩ := hCA (dividedPowersBot O) l s (tfBase_ol h (by omega)) q (Ideal.Quotient.mk ⊥)
    (fun _ => rfl) c
  have hgL := hCG cL
  have hgO := hCG cO
  have hDQ : TO q l s {W} cO.D := ⟨hTF, W, rfl, cO.inV⟩
  have hDP : St (⊤ : ObjectProperty (Thick (Lm h q m))) {W} cL.D := ⟨trivial, W, rfl, cL.inV⟩
  have hT : Good (l := l) cO.D m := hQ _ hDQ
  have hevt : ∀ i, ev cO.D cO.inV (c.t i) = Ideal.Quotient.mk _ (cO.t i) := fun i => by rw [hev, ht]
  obtain ⟨σ, hσ⟩ := exists_sig h c m cL hgL hcL cO hevt hT
  have hσb := GlobalTheory.T.chart_lift_tensor_compat h c m cL hcL cO e hi ht hev hT σ hσ
  let E := frameC (Ideal.Quotient.mk (Ideal.span {(l : O) ^ m}))
    (cL.frame hgL (St (⊤ : ObjectProperty (Thick (Lm h q m))) {W}) (fun T hT => by
      obtain ⟨-, V, rfl, hV⟩ := hT
      exact hV) hDP)
  let E' := cO.frame hgO (TO q l s {W}) (fun T hT => by
      obtain ⟨-, V, rfl, hV⟩ := hT
      exact hV) hDQ
  let M := gQ h (TO q l s {W}) m hQ (St ⊤ {W}) hP
  let e' : E.D ⟶ M.G.obj E'.D := ObjectProperty.homMk σ
  have he : M.Fr E E' e' := by
    intro i T s₁ s₂
    change gρ h (TO q l s {W}) m hQ (St ⊤ {W}) hP T (gφ s₂.hom m (σ.φ (cL.t i)) - gφ s₁.hom m (σ.φ (cL.t i))) =
      Ideal.Quotient.mk _ (s₂.hom.φ (cO.t i) - s₁.hom.φ (cO.t i))
    rw [hσ]
    rfl
  let b : ℤ → IdF (sP (TO q l s {W})).A := fun r => stdI (TO q l s {W}) (some r) ((l : O) ^ m)
  have hb : ∀ (r : ℤ) T, (IdF.span (sP (TO q l s {W})).A ((l : O) ^ m)).S T ≤ (b r).S T := fun r T => le_sup_right
  have key := hLoc M (polyC _ PL) PO E E' e' he b hb s (polyC_crit _ PL 0 (hPL 0).2.1)
    (fun r hr => (hPO r hr).2 _) (fun r' h1 h2 => by
      have hr1 : 1 ≤ r' := by omega
      have hle : (b r').S E'.D ≤ (IdF.span (sP (TO q l s {W})).A ((l : O) ^ m)).S E'.D := by
        refine sup_le ?_ le_rfl
        have : cO.D.pdPow r'.toNat = ⊥ := dividedPowerFiltration_bot _ (by rw [cO.J_eq]; exact Ideal.map_bot) (by omega)
        exact this.le.trans bot_le
      exact (o_bij h _ m hQ _ hP (b r') (hb r') E'.D hle).comp hσb) j
  have hb' : ∀ T, (stdI (TO q l s {W}) none ((l : O) ^ m)).S T = (b s).S T := by
    intro T
    have : T.obj.pdPow (s : ℤ).toNat = ⊥ := by
      have := T.property.1.1
      simpa using this
    change (⊥ : Ideal T.obj.B) ⊔ _ = T.obj.pdPow (s : ℤ).toNat ⊔ _
    rw [this]
  have hB := sqLe_bij (a := IdF.top (sP (TO q l s {W})).A) (a' := IdF.top (sP (TO q l s {W})).A) (fun _ => rfl) hb' j
  refine (Function.Bijective.of_comp_iff' hB _).1 ?_
  have e2 : ⇑((sqLe (a := IdF.top (sP (TO q l s {W})).A) (a' := IdF.top (sP (TO q l s {W})).A) (fun _ => le_rfl)
      (fun T => (hb' T).le)).pull j) ∘ ⇑((gP h (TO q l s {W}) m hQ (St ⊤ {W}) hP).pull j) =
      ⇑((M.o (b s) (hb s)).pull j) :=
    funext fun x => (gQ_o h _ m hQ _ hP (b s) (hb s) (fun T => (hb' T).le) j x).symm
  rw [e2]
  exact key
end GlobalTheory.CompanionTheory.DisoHm
