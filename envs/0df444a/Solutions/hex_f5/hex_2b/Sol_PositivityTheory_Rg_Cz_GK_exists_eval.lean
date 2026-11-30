-- Prove2me | solution 1 for PositivityTheory.Rg.Cz.GK.exists_eval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:45:42.238074+00:00
-- url     : https://prove2.me/submissions/e3992a8a-01e8-4cad-938f-564a653b8a20

import Definitions.hex_ed.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_CompactUnitaryGroups_IsCompactUnitaryGroup
import Definitions.hex_65.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_UnitaryCurves_ExistsUnitaryCurve
import Definitions.hex_2f.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfinitesimalCharacterQuantumDet
import Definitions.hex_fb.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CommuteCapOfCommuteEop
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_e0.hex_8d.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_UnitaryCurves_StarMulOfPlaces
import Theorems.hex_31.hex_f4.Thm_PositivityTheory_Rg_Cz_GK_exists_comb_of_sep


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh GlobalTheory.WigAlg Formalism.REAL
open scoped Classical
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Cz PositivityTheory.Rg.Cz.GK
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace PositivityTheory.Rg.Cz.GK
theorem _root_.solution {π : CuspSub E a} (S : Submodule ℂ π.V) [FiniteDimensional ℂ S] (lam : π.V →ₗ[ℂ] ℂ) :
    ∃ (s : Finset (GA E a)) (c : GA E a → ℂ), ∀ v ∈ S, lam v = ∑ g ∈ s, c g * v.1.1 g := by
  let ev : GA E a → Module.Dual ℂ S := fun g =>
    { toFun := fun v => v.1.1.1 g
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  obtain ⟨s, c, h⟩ := exists_comb_of_sep ev (fun v hv => Subtype.ext (Subtype.ext (Subtype.ext (funext hv))))
    (lam ∘ₗ S.subtype)
  exact ⟨s, c, fun v hv => h ⟨v, hv⟩⟩
end PositivityTheory.Rg.Cz.GK
