-- Prove2me | Theorems.hex_10.hex_c2.Thm_Formalism_L2_GlobalTheoryTheory_Br_symmetric_clauses_of_four
-- name    : Formalism.L2.GlobalTheoryTheory.Br.symmetric_clauses_of_four
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T15:18:15.36138+00:00
-- url     : https://prove2.me/theorems/10c24c30-402b-5994-95ff-6ccd706f756b
-- title:
--   Br: symmetric clauses of four
-- statement:
--   The Br construction uses the symmetric clauses of four property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/ClassMapEstimateOfPartial.lean#L36-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/ClassMapEstimateOfPartial.lean#L36-L38

import Definitions.hex_c5.hex_90.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_ArchimedeanSignatureMatchingOfTrivialBranchingSymm
import Definitions.hex_82.hex_14.Def_Formalism_LocalToGlobal_HilbertRowConditions_RowPin
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Definitions.hex_51.hex_b2.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_ClassMapEstimateOfPartial
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Br
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms
variable {D : D7} {u : D.what₂.Word} {Ch : ℕ → Type} {chOf : ∀ i, (D.mem u).C.cls i → Ch i}

theorem Formalism.L2.GlobalTheoryTheory.Br.symmetric_clauses_of_four (h1 : ClassMapInjective) (h2 : StabiliserMapBijective) (h3 : FormsCarriedToComplement) (h4 : NormBoundAtInfinity) : ClassMapPropertiesOfSymmetricForms := by sorry
