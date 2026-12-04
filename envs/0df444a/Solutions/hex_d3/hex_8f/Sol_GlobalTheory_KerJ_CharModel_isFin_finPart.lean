-- Prove2me | solution 1 for GlobalTheory.KerJ.CharModel.isFin_finPart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T18:07:43.561638+00:00
-- url     : https://prove2.me/submissions/30c244c5-303c-43a4-a110-83206652f1c4

import Mathlib
import Definitions.hex_05.hex_03.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_MtType
import Definitions.hex_49.hex_65.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InfDiagMulFinPartI
import Definitions.hex_d7.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DeterminantCharacterUnitaryApply
import Definitions.hex_52.hex_59.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitary
import Definitions.hex_c0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntValuationEqOfMem
import Definitions.hex_57.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_KernelCharactersEqReference
import Theorems.hex_77.hex_39.Thm_GlobalTheory_Mem_Chr_finPartI_eq_self


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KerJ GlobalTheory.KerJ.CharModel
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host
open GlobalTheory.Mem.Chr (finPartI finPartI_eq_self unitIdl)
variable {L : Type} [Field L] [NumberField L]
namespace GlobalTheory.KerJ.CharModel
theorem _root_.solution (a : Ideles L) : IsFinIdele (finPartI L a) := fun _ => rfl
end GlobalTheory.KerJ.CharModel
