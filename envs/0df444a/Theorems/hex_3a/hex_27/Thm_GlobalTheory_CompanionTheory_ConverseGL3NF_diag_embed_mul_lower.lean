-- Prove2me | Theorems.hex_3a.hex_27.Thm_GlobalTheory_CompanionTheory_ConverseGL3NF_diag_embed_mul_lower
-- name    : GlobalTheory.CompanionTheory.ConverseGL3NF.diag_embed_mul_lower
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:07:07.438586+00:00
-- url     : https://prove2.me/theorems/3a27cea6-72fd-5669-9b79-5bf9cd9c1a92
-- title:
--   Converse GL3 NF: diag embed mul lower
-- statement:
--   The Converse GL3 NF construction uses the diag embed mul lower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/Gl3ConstantTermUnipotent.lean#L90-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/Gl3ConstantTermUnipotent.lean#L90-L98

import Mathlib
import Definitions.hex_e2.hex_68.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteAdelicGaussians_UpperRightUnipotentInvariance
import Definitions.hex_eb.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Gl3ConstantTermUnipotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.GA
open GroundTheory.Automorphic.FourierWhittaker
open scoped NumberField.AdeleRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConverseGL3NF
variable {K : Type} [Field K] [NumberField K]
local notation "A" => algebraMap K 𝔸[K]

theorem GlobalTheory.CompanionTheory.ConverseGL3NF.diag_embed_mul_lower (γ : GL (Fin 2) K) (h11 : γ.val 1 1 = 0) {t : K} (ht : t * γ.val 1 0 = γ.val 0 1)
    (c : 𝔸[K]) : diaK (e1 K γ) * lowM c = uni (A t * c) 0 0 * diaK (e1 K γ) := by sorry
