-- Prove2me | Theorems.hex_18.hex_d3.Thm_P2M_Formalism_MainNotions_DIV_Proofs_QuadraticNormBounds__S_le_7279cd53f523
-- name    : P2M_Formalism_MainNotions_DIV_Proofs_QuadraticNormBounds__S_le_7279cd53f523
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:18:49.906368+00:00
-- url     : https://prove2.me/theorems/18d3fe50-a263-5b76-a5e8-b1219880dcbf
-- title:
--   P2 M Formalism Main Notions DIV Proofs Quadratic Norm Bounds  S le 7279cd53f523: P2 M Formalism Main Notions DIV Proofs Quadratic Norm Bounds  S le 7279cd53f523
-- statement:
--   The P2 M Formalism Main Notions DIV Proofs Quadratic Norm Bounds  S le 7279cd53f523 construction uses the P2 M Formalism Main Notions DIV Proofs Quadratic Norm Bounds  S le 7279cd53f523 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/SlopeExcess/SummableAbsNormRpow.lean#L154-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/SlopeExcess/SummableAbsNormRpow.lean#L154-L158

import Mathlib
import Definitions.hex_80.hex_99.Def_Formalism_SharpRestriction_Divisibility_FunctionModelRallisFromInputs
import Definitions.hex_98.hex_eb.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_SummableAbsNormRpow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter Topology Asymptotics
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Proofs Formalism.MainNotions.DIV.Proofs.QuadraticNormBounds
open Formalism.MainNotions.SchurIrreducible Formalism.MainNotions.PDVS MeasureTheory
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem P2M_Formalism_MainNotions_DIV_Proofs_QuadraticNormBounds__S_le_7279cd53f523 (n M : ℕ) (S : Finset (Pl F)) : ∀ w j, ‖εS E n M S w j‖ ≤ 1 := by sorry

alias «Formalism».«MainNotions».«DIV».«Proofs».«QuadraticNormBounds».«εS_le» := P2M_Formalism_MainNotions_DIV_Proofs_QuadraticNormBounds__S_le_7279cd53f523
