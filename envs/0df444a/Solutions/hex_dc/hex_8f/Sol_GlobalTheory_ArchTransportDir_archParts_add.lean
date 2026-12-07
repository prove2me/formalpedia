-- Prove2me | solution 1 for GlobalTheory.ArchTransportDir.archParts_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T11:29:33.949702+00:00
-- url     : https://prove2.me/submissions/4b27c52e-d179-4f52-93aa-76596568b450

import Mathlib
import Definitions.hex_24.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransportF
import Definitions.hex_24.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdeleJoinZero
import Definitions.hex_10.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationDarbouxCoordinates
import Theorems.hex_e6.hex_a0.Thm_GlobalTheory_ArchTransportDir_toM_add
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
open GlobalTheory GlobalTheory.ArchTransportDir
variable (F : Type) [Field F] [NumberField F]
variable {F} {κ : Type} [Fintype κ]
local notation "toM" => InfiniteAdeleRing.ringEquiv_mixedSpace F
namespace GlobalTheory.ArchTransportDir
theorem _root_.solution (y y' : (κ → AF F) × (κ → AF F)) : archParts (y + y') = archParts y + archParts y' :=
  Prod.ext (funext fun i => toM_add (y.1 i) (y'.1 i)) (funext fun i => toM_add (y.2 i) (y'.2 i))
end GlobalTheory.ArchTransportDir
