-- Prove2me | Theorems.hex_46.hex_56.Thm_Formalism_L2_AlgTh_flat_single
-- name    : Formalism.L2.AlgTh.flat_single
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:56:49.008582+00:00
-- url     : https://prove2.me/theorems/4656f69c-3870-5191-8c02-ab7d6ee65da2
-- title:
--   Alg Th: flat single
-- statement:
--   The Alg Th construction uses the flat single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/AlgebraicTheory/AlgebraicTheoryProofs/KerJet.lean#L73-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/AlgebraicTheory/AlgebraicTheoryProofs/KerJet.lean#L73-L83

import Definitions.hex_2b.hex_4f.Def_Formalism_LocalToGlobal_AlgebraicTheory_DefsKer
import Definitions.hex_fc.hex_9f.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_IteratedDerivLine
import Definitions.hex_c7.hex_63.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_KerJet
import Theorems.hex_c1.hex_30.Thm_Formalism_L2_Th1_H_cntVec_apply
import Theorems.hex_c9.hex_ca.Thm_Formalism_L2_Th1_H_taylorMv_coeff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.AlgTh
open Formalism.L2.Th1.H (taylorMv cntVec cntVec_apply taylorMv_coeff)
open Formalism.L2.Ker (DVar VCx coordX derivAt0)
open Formalism.DworkPowerSeriesWeights (mfact)
open KerJet

theorem Formalism.L2.AlgTh.flat_single (T : Type) [Fintype T] [DecidableEq T] (a b : ℕ) (k : DVar T a b) :
    flat T a b (Pi.single k (1 : ℂ)) = coordX k := by sorry
