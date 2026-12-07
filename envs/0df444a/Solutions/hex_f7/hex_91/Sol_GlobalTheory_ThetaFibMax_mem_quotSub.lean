-- Prove2me | solution 1 for GlobalTheory.ThetaFibMax.mem_quotSub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:19:46.349974+00:00
-- url     : https://prove2.me/submissions/c23f48dc-aa4e-447a-87ba-9398c0cdf7f8

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_8a.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PureLApply
import Definitions.hex_86.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivOpSpec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThetaFibMax
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
variable {M : Type} [AddCommGroup M] [Module ℂ M] (s : Set (Module.End ℂ M))
namespace GlobalTheory.ThetaFibMax
theorem _root_.solution (Nr : Submodule (Algebra.adjoin ℂ s) M) (T : Submodule ℂ (M ⧸ Nr))
    (hT : ∀ A ∈ s, ∀ x : M, Nr.mkQ x ∈ T → Nr.mkQ (A x) ∈ T) (q : M ⧸ Nr) : q ∈ quotSub s Nr T hT ↔ q ∈ T :=
  Iff.rfl
end GlobalTheory.ThetaFibMax
