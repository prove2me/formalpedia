-- Prove2me | solution 1 for GlobalTheory.ToricFactor.over_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T06:16:00.304589+00:00
-- url     : https://prove2.me/submissions/cbd45c0e-83ef-4930-a85b-4cf2eee15c2d

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_dc.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ToNatAddValMul
import Definitions.hex_40.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PropEOfAdmissible
import Theorems.hex_98.hex_0f.Thm_GlobalTheory_ToricFactor_isConjPl_symm
import Theorems.hex_44.hex_e7.Thm_GlobalTheory_ToricFactor_isConjPl_unique

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys
open scoped TensorProduct
open GlobalTheory GlobalTheory.ToricFactor
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} (X : NTw D.R D.host D.what₂ D.LL0 N)
namespace GlobalTheory.ToricFactor
theorem _root_.solution {P v v' : PlE D.host} (h : Over P v) (h' : IsConjPl D.host v v') : Over P v' := by
  rcases h with rfl | h
  · exact Or.inr h'
  · exact Or.inl (isConjPl_unique h' (isConjPl_symm h))
end GlobalTheory.ToricFactor
