-- Prove2me | solution 1 for Formalism.L2.Col.natural_weight_antitone
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T20:07:49.684147+00:00
-- url     : https://prove2.me/submissions/726c3e1b-6633-4341-bbaf-58fd85c3022f

import Mathlib
import Definitions.hex_d2.hex_3a.Def_Formalism_LocalToGlobal_Columns_BrzoPairAtZeroRight
import Definitions.hex_81.hex_52.Def_Formalism_LocalToGlobal_Columns_BzdConjTTranspose
import Definitions.hex_12.hex_d6.Def_Formalism_LocalToGlobal_Columns_SliceIntegralDeltaNeBot
import Definitions.hex_61.hex_fc.Def_Formalism_LocalToGlobal_Columns_FactorialSumLePowMulProd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module MvPolynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HermitianLatticesTheory Formalism.HN Formalism.HermitianLattices.TraceIntegrality
namespace Formalism.L2.Col
theorem _root_.solution {n : ℕ} (lam : DomWeight n) : Antitone lam.natW := fun a b hab => by
  show (lam.w b - lam.detShift).toNat ≤ (lam.w a - lam.detShift).toNat
  exact Int.toNat_le_toNat (sub_le_sub_right (lam.anti hab) _)
end Formalism.L2.Col
