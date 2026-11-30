-- Prove2me | solution 1 for GlobalTheory.Osc.nonempty_fockData_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:05:26.462361+00:00
-- url     : https://prove2.me/submissions/98513bcc-9c19-4234-be29-4e7c8f164f94

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_91.hex_04.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousOfDense
import Definitions.hex_a4.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NotTrivialAndTwist
import Definitions.hex_d7.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGrpDataMapHaar
import Definitions.hex_fd.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCoverTensorHom
import Definitions.hex_81.hex_33.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_OscActMonomialOfUnique
import Theorems.hex_b6.hex_fb.Thm_GlobalTheory_exists_cover_tensor_hom


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open Formalism.BasicNotions.TH MvPolynomial GlobalTheory.FockAlg
open scoped Matrix
open Oscillator
attribute [instance] Osc.nacg Osc.ips Osc.cs
open GlobalTheory.Osc
variable {P Q : ℕ} {T0 : GrpData P Q}
variable {p q r s : ℕ} {T : GrpData (p * r + q * s) (p * s + q * r)} {T1 : GrpData p q} {T2 : GrpData r s}
namespace GlobalTheory.Osc
theorem _root_.solution : Nonempty (FockData T T1 T2) ↔ Nonempty (Osc _ _ T) := by
  refine ⟨fun ⟨F⟩ => ⟨ofFockData F⟩, fun ⟨O⟩ => ?_⟩
  obtain ⟨emb, h1, h2⟩ := exists_cover_tensor_hom p q r s T T1 T2
  exact ⟨O.toFockData emb h1 h2⟩
end GlobalTheory.Osc
