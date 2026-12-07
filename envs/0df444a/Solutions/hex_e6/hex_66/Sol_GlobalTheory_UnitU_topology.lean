-- Prove2me | solution 1 for GlobalTheory.UnitU.topology
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T21:18:18.215543+00:00
-- url     : https://prove2.me/submissions/42f9605f-6aac-420d-be79-7ddcc8f27c94

import Mathlib
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_37.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitOfCocompact
import Definitions.hex_cd.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsMulRightInvariantOfFundamentalDomain
import Theorems.hex_ad.hex_ea.Thm_GlobalTheory_UnitU_isClosedEmbedding_val
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b9.hex_c3.Thm_GlobalTheory_MixModel_lattice_Mx


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.MixModel GlobalTheory.MixPer
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.UnitU
variable {D : D7} {ρ : ℕ}
namespace GlobalTheory.UnitU
theorem _root_.solution (D : D7) (ρ : ℕ) :
    LocallyCompactSpace (UX D ρ) ∧ SecondCountableTopology (UX D ρ) ∧ T2Space (UX D ρ) := by
  obtain ⟨-, hlc, hsc, ht2, -⟩ := lattice_Mx D ρ ρ
  haveI : LocallyCompactSpace (Matrix (Fin ρ) (Fin ρ) (AE D)) := hlc
  haveI : SecondCountableTopology (Matrix (Fin ρ) (Fin ρ) (AE D)) := hsc
  haveI : T2Space (Matrix (Fin ρ) (Fin ρ) (AE D)) := ht2
  have he := isClosedEmbedding_val D ρ
  exact ⟨he.locallyCompactSpace, he.isInducing.secondCountableTopology, he.isEmbedding.t2Space⟩
end GlobalTheory.UnitU
