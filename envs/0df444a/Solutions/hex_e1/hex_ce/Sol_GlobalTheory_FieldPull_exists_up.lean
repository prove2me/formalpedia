-- Prove2me | solution 1 for GlobalTheory.FieldPull.exists_up
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T06:32:26.856461+00:00
-- url     : https://prove2.me/submissions/992d6bff-cfa9-4dbd-af54-531ff14cafdb

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_3a.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsCountableClosed
import Definitions.hex_bb.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_CompRel
import Definitions.hex_4b.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIntegralDegenerationValuesStatement
import Definitions.hex_0f.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HomTransport
import Definitions.hex_fd.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsDegenerationValuesOverSubfieldStatement
import Definitions.hex_d8.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTorsionPairDescentAlgClosedSubfieldStatement
import Definitions.hex_4a.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsDegenerationValuesIsoFieldPullbackStatement
import Definitions.hex_6d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsPullQk
import Definitions.hex_26.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFiniteCubeInduction
import Definitions.hex_7b.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsAddInjective
import Definitions.hex_85.hex_63.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_DetCondIffOfFieldExtension
import Definitions.hex_2f.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsCountableModel
import Theorems.hex_d8.hex_5d.Thm_GlobalTheory_FieldPull_exact_of_pull
import Theorems.hex_1b.hex_eb.Thm_GlobalTheory_FieldPull_det_iff
import Theorems.hex_3c.hex_95.Thm_GlobalTheory_FieldPull_exists_values
import Theorems.hex_18.hex_c0.Thm_GlobalTheory_ActDescent_exists_oAct
import Theorems.hex_a7.hex_5b.Thm_GlobalTheory_ArcPull_IsFibreIso_base
import Theorems.hex_85.hex_00.Thm_GlobalTheory_ArcPull_exists_oAct
import Theorems.hex_f0.hex_77.Thm_GlobalTheory_ArcPull_traceFormTwistIso_of_pullback
import Theorems.hex_e2.hex_d8.Thm_GlobalTheory_DegPull_exists_isPullDeg
import Theorems.hex_43.hex_b4.Thm_GlobalTheory_PsiEvenPull_psiEven_pull
import Theorems.hex_c3.hex_3f.Thm_GlobalTheory_PsiSpread_exists_psiOn
import Theorems.hex_7c.hex_37.Thm_GlobalTheory_TauPull_tauBimult_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
open GlobalTheory GlobalTheory.FieldPull
open GlobalTheory.ArcPull GlobalTheory.PsiEvenPull GlobalTheory.TorusExt GlobalTheory.QkPullEquiv
attribute [local instance] gtGroup
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
variable {R K F : Type} [CommRing R] [IsDomain R] [Field K] [Field F] [Algebra (FractionRing R) F]
  [Algebra (FractionRing K) F] {φ : R →+* K}
namespace GlobalTheory.FieldPull
theorem _root_.solution (hL : Laws) (hGt : BrGtSt) [IsAlgClosed F] (hF : ArcPull.Compat φ F) (A : ArcF D R F) :
    ∃ A' : ArcF D K F, Exact (RingHom.id F) A' A := by
  let _ := H.starRing
  have hG := hL.globalFns
  have hφ : Function.Injective φ := fun x y h => IsFractionRing.injective R (FractionRing R)
    ((algebraMap (FractionRing R) F).injective ((hF x).trans (h ▸ (hF y).symm)))
  obtain ⟨W, hW, hψ⟩ := PsiSpread.exists_psiOn A.D₀ A.bimult
  obtain ⟨D', hD, -, -⟩ := DegPull.exists_isPullDeg hL.polBaseChange R K φ A.D₀ W hψ (by
    have : (specOf φ).base (genericPoint (Spec (CommRingCat.of K))) = genericPoint (Spec (CommRingCat.of R)) := by
      rw [genericPoint_eq_bot_of_affine, genericPoint_eq_bot_of_affine]
      exact PrimeSpectrum.ext (Ideal.comap_bot_of_injective φ hφ)
    rw [this]; exact hW)
  let _ : Module (𝓞 E) D'.X := hD.xe.module (𝓞 E)
  have hx : ∀ (a : 𝓞 E) y, hD.xe (a • y) = a • hD.xe y := fun a y => hD.xe.apply_symm_apply _
  have hB' := TauPull.tauBimult_pull hG hD A.bimult
  have he' := psiEven_pull hG _ _ φ _ _ hD A.even
  obtain ⟨oa', ho⟩ := exists_oAct hD hG hφ A.oa hx
  obtain ⟨N, ν, hq⟩ := exists_values (F := F) hL hGt D' he' hB'
  choose q hq using hq
  let A' : ArcF D K F :=
    { D₀ := D', oa := oa', even := he', bimult := hB', w0 := traceFormTwistIso_of_pullback hD hφ hx ho A.w0, ρ := A.ρ, ρ_sq := A.ρ_sq,
      det := fun τ => (det_iff hD hx ho hF τ _).2 (A.det τ), I := pullTate hG hD hx ho A.bimult hB' hF A.I,
      N := N, ν := ν, q := fun n a => q n _, hq := fun n a => hq n _, closed := inferInstance }
  exact ⟨A', (exact_of_pull hG (A := A) (A' := A') hD hF hx rfl rfl fun _ _ => rfl).2⟩
end GlobalTheory.FieldPull
