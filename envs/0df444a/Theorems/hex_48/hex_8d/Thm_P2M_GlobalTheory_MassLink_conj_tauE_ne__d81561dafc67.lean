-- Prove2me | Theorems.hex_48.hex_8d.Thm_P2M_GlobalTheory_MassLink_conj_tauE_ne__d81561dafc67
-- name    : P2M_GlobalTheory_MassLink_conj_tauE_ne__d81561dafc67
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T19:40:49.8215+00:00
-- url     : https://prove2.me/theorems/488d53f4-1817-5535-b347-e01901cccd13
-- title:
--   P2 M Global Theory Mass Link conj tau E ne  d81561dafc67: P2 M Global Theory Mass Link conj tau E ne  d81561dafc67
-- statement:
--   The P2 M Global Theory Mass Link conj tau E ne  d81561dafc67 construction uses the P2 M Global Theory Mass Link conj tau E ne  d81561dafc67 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmTypeFromConjugateComplement.lean#L16-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmTypeFromConjugateComplement.lean#L16-L24

import Mathlib
import Definitions.hex_8a.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsRestFurther
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_ab.hex_13.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasSign
import Definitions.hex_3a.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmTypeFromConjugateComplement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2 Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.FWT GlobalTheory.CovTop
open scoped TensorProduct
open GlobalTheory GlobalTheory.MassLink

theorem P2M_GlobalTheory_MassLink_conj_tauE_ne__d81561dafc67 (D : D7) (ρ ρ' : D.what₂.Tau) :
    ComplexEmbedding.conjugate (TH.tauE D ρ) ≠ TH.tauE D ρ' := by sorry

alias «GlobalTheory».«MassLink».«conj_tauE_ne'» := P2M_GlobalTheory_MassLink_conj_tauE_ne__d81561dafc67
