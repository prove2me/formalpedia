-- Prove2me | Theorems.hex_3a.hex_67.Thm_P2M_Formalism_MainNotions_N_K_Norm_map_smul_one__c9c5747644fe
-- name    : P2M_Formalism_MainNotions_N_K_Norm_map_smul_one__c9c5747644fe
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:09:29.047596+00:00
-- url     : https://prove2.me/theorems/3a679606-44b6-450d-a8d9-cdd3e88af7af
-- title:
--   P2 M Formalism Main Notions N K Norm map smul one  c9c5747644fe: P2 M Formalism Main Notions N K Norm map smul one  c9c5747644fe
-- statement:
--   The P2 M Formalism Main Notions N K Norm map smul one  c9c5747644fe construction uses the P2 M Formalism Main Notions N K Norm map smul one  c9c5747644fe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/GlobalIndexTheoremPlacesOfRNAdm.lean#L469-L474
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/GlobalIndexTheoremPlacesOfRNAdm.lean#L469-L474

import Definitions.hex_b7.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingDataOfIdempotents
import Definitions.hex_ed.hex_8f.Def_Formalism_AdmissibleDesigns_InvariantsEqBotIff
import Definitions.hex_58.hex_41.Def_Formalism_AdmissibleDesigns_GlobalIndexTheoremPlacesOfRNAdm
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Polynomial Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.Norm
variable {O K : Type} [CommRing O] [CommRing K] [Algebra O K] {n : Type} [Fintype n] [DecidableEq n]

theorem P2M_Formalism_MainNotions_N_K_Norm_map_smul_one__c9c5747644fe (c : O) : (c • (1 : Matrix n n O)).map (algebraMap O K) = algebraMap O K c • (1 : Matrix n n K) := by sorry

alias «Formalism».«MainNotions».«N».«K».«Norm».«map_smul_one'» := P2M_Formalism_MainNotions_N_K_Norm_map_smul_one__c9c5747644fe
