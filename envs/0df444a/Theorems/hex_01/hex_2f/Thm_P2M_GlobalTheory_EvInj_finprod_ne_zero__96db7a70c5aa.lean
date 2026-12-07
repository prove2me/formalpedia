-- Prove2me | Theorems.hex_01.hex_2f.Thm_P2M_GlobalTheory_EvInj_finprod_ne_zero__96db7a70c5aa
-- name    : P2M_GlobalTheory_EvInj_finprod_ne_zero__96db7a70c5aa
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:27:13.285524+00:00
-- url     : https://prove2.me/theorems/012f2744-c153-5b0c-b370-1fd51b3374bb
-- title:
--   P2 M Global Theory Ev Inj finprod ne zero  96db7a70c5aa: P2 M Global Theory Ev Inj finprod ne zero  96db7a70c5aa
-- statement:
--   The P2 M Global Theory Ev Inj finprod ne zero  96db7a70c5aa construction uses the P2 M Global Theory Ev Inj finprod ne zero  96db7a70c5aa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilEigenInjectiveExtends.lean#L12-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilEigenInjectiveExtends.lean#L12-L17

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_b5.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OfInfProjInfMulOfFinProjFin
import Definitions.hex_74.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilEigenInjectiveExtends
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
open GlobalTheory GlobalTheory.EvInj

theorem P2M_GlobalTheory_EvInj_finprod_ne_zero__96db7a70c5aa {ι : Type} {g : ι → ℂ} (h : ∀ i, g i ≠ 0) : ∏ᶠ i, g i ≠ 0 := by sorry

alias «GlobalTheory».«EvInj».«finprod_ne_zero'» := P2M_GlobalTheory_EvInj_finprod_ne_zero__96db7a70c5aa
