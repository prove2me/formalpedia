-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CTFin.Slice1.kfin_of_coeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:54:07.163851+00:00
-- url     : https://prove2.me/submissions/acb44449-21eb-44d6-906b-7a42dcf3df1d

import Mathlib
import Definitions.hex_30.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneMemGoodCT
import Definitions.hex_1f.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDimCoefficientsFiniteDetermining
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_fb.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CommuteCapOfCommuteEop
import Definitions.hex_b8.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommuteRtOfMemZalg
import Theorems.hex_4b.hex_27.Thm_GlobalTheory_CompanionTheory_CTFin_Slice1_fd_span_of_forall_mem
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_9a.hex_85.Thm_GlobalTheory_CompanionTheory_CTFin_UniSol_finiteDimensional_coeffSpan


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl GlobalTheory.CompanionTheory.CTFin Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CTFin GlobalTheory.CompanionTheory.CTFin.Slice1
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.CompanionTheory.CTFin.Slice1
theorem _root_.solution {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (ρ : Representation ℂ (Kinf E a) W)
    (φ : Sm E a) (h : ∀ g : GA E a, (fun k : Kinf E a => (cptRep E a k φ).1 g) ∈ GlobalTheory.Published.AutFin.coeffSpan ρ) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k => cptRep E a k φ)) := by
  haveI := GlobalTheory.CompanionTheory.CTFin.UniSol.finiteDimensional_coeffSpan ρ
  haveI := fd_span_of_forall_mem _ (fun k => (cptRep E a k φ).1) h
  let S := Submodule.span ℂ (Set.range fun k => cptRep E a k φ)
  have e : S.map (Sm E a).subtype = Submodule.span ℂ (Set.range fun k => (cptRep E a k φ).1) := by
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  haveI : FiniteDimensional ℂ (S.map (Sm E a).subtype) := by rw [e]; infer_instance
  exact (Submodule.equivMapOfInjective _ (Submodule.injective_subtype _) S).symm.finiteDimensional
end GlobalTheory.CompanionTheory.CTFin.Slice1
