-- Prove2me | Theorems.hex_1f.hex_89.Thm_GlobalTheory_FibAdel_kron_mul
-- name    : GlobalTheory.FibAdel.kron_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:38:06.764048+00:00
-- url     : https://prove2.me/theorems/1f895766-83ab-54bd-be2b-4a28c93c6db8
-- title:
--   Fib Adel: kron mul
-- statement:
--   The Fib Adel construction uses the kron mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FibreActionPreservesAdelicMatrices.lean#L24-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FibreActionPreservesAdelicMatrices.lean#L24-L30

import Definitions.hex_f3.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdelicOne
import Definitions.hex_07.hex_07.Def_Formalism_LocalToGlobal_CMDeterminantIdeals_StatementG
import Definitions.hex_be.hex_bc.Def_Formalism_PolynomialDimension_WeylDim
import Definitions.hex_30.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KronIdentity
import Definitions.hex_ae.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreActionPreservesAdelicMatrices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.DualWeyl GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.DefPt MvPolynomial
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.FibAdel
open Formalism.HermitianLatticesTheory (localization₂)
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.FibAdel.kron_mul {T : Type} [Fintype T] [DecidableEq T] {J : T → Type} [∀ t, Fintype (J t)] {R : Type} [CommRing R]
    (M M' : ∀ t, Matrix (J t) (J t) R) : kron M * kron M' = kron fun t => M t * M' t := by sorry
