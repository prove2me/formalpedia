-- Prove2me | Theorems.hex_1c.hex_dd.Thm_P2M_Formalism_L2_GlobalTheoryTheory_Br_coP_inj_of_isUnit_det__6a94cae05b1a
-- name    : P2M_Formalism_L2_GlobalTheoryTheory_Br_coP_inj_of_isUnit_det__6a94cae05b1a
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T15:55:06.338478+00:00
-- url     : https://prove2.me/theorems/1cdd2760-cda3-5816-ace1-026e6cbfafbc
-- title:
--   P2 M Formalism L2 Global Theory Theory Br co P inj of is Unit det  6a94cae05b1a: P2 M Formalism L2 Global Theory Theory Br co P inj of is Unit det  6a94cae05b1a
-- statement:
--   The P2 M Formalism L2 Global Theory Theory Br co P inj of is Unit det  6a94cae05b1a construction uses the P2 M Formalism L2 Global Theory Theory Br co P inj of is Unit det  6a94cae05b1a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/BrExistsOfRestS.lean#L132-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/BrExistsOfRestS.lean#L132-L143

import Definitions.hex_c5.hex_90.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_ArchimedeanSignatureMatchingOfTrivialBranchingSymm
import Definitions.hex_ca.hex_d3.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_BrExistsOfRestS
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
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
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Matrix MvPolynomial NumberField
variable {D : D7} {u : D.what₂.Word} {Ch : ℕ → Type} {chOf : ∀ i, (D.mem u).C.cls i → Ch i}
variable (Tf : FormsTiedSym D u Ch chOf)
  (B : D.what₂.places.Pl → (D.fm u).clsP → Matrix (Fin (D.R.N D.R.m - 1)) (Fin (D.R.N D.R.m - 1)) D.host.E)
  (hB : ∀ w c, IsUnit (B w c).det)
include hB

theorem P2M_Formalism_L2_GlobalTheoryTheory_Br_coP_inj_of_isUnit_det__6a94cae05b1a : ∀ w, ∀ z ∈ (D.fm u).ptC, coPTS Tf B w z = 0 → z = 0 := by sorry

alias «Formalism».«L2».«GlobalTheoryTheory».«Br».«coP_inj_of_isUnit_det'» := P2M_Formalism_L2_GlobalTheoryTheory_Br_coP_inj_of_isUnit_det__6a94cae05b1a
