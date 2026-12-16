-- Prove2me | Theorems.hex_31.hex_ce.Thm_GlobalTheory_ReBase_prM_fromBlocks
-- name    : GlobalTheory.ReBase.prM_fromBlocks
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:43:23.629404+00:00
-- url     : https://prove2.me/theorems/31ce8d3c-334e-5d39-89a8-d1eabe988cf7
-- title:
--   Re Base: pr M from Blocks
-- statement:
--   The Re Base construction uses the pr M from Blocks property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/ReBaseArch.lean#L66-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/ReBaseArch.lean#L66-L71

import Mathlib
import Definitions.hex_53.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicWeilRepSchrodingerModelUnique
import Definitions.hex_89.hex_d0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ProductMap
import Definitions.hex_2a.hex_e5.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ReBaseArch
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_f2.hex_10.Thm_GlobalTheory_LocalQuad_HermClass_Congr_fromBlocks

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped Matrix TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ReBase
variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.ReBase.prM_fromBlocks (e : R) (he : e * e = e) {M : Matrix ι ι A} (h : (1 - e) • (M - 1) = 0) :
    prM e he (ι ⊕ ι) (Matrix.fromBlocks M 0 0 1) = Matrix.fromBlocks M 0 0 1 := by sorry
