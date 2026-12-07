-- Prove2me | Theorems.hex_17.hex_d3.Thm_GlobalTheory_CompanionTheory_GAKMajInj_exists_nx_mul
-- name    : GlobalTheory.CompanionTheory.GAKMajInj.exists_nx_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:06:31.572678+00:00
-- url     : https://prove2.me/theorems/17d35ac8-f937-58dd-b462-bd5443259491
-- title:
--   GAKMaj Inj: exists nx mul
-- statement:
--   The GAKMaj Inj construction uses the exists nx mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsNxMul.lean#L11-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsNxMul.lean#L11-L46

import Definitions.hex_e2.hex_68.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteAdelicGaussians_UpperRightUnipotentInvariance
import Definitions.hex_ba.hex_80.Def_GroundTheory_AutomorphicForms_ReductionFinite
import Definitions.hex_68.hex_ce.Def_GroundTheory_AutomorphicForms_ReductionMahler
import Definitions.hex_ce.hex_34.Def_GroundTheory_GlobalFields_TateThesis_AdelePoissonUniform
import Definitions.hex_df.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsNxMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.GA
open scoped NumberField.AdeleRing Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GAKMajInj

theorem GlobalTheory.CompanionTheory.GAKMajInj.exists_nx_mul (K : Type) [Field K] [NumberField K] (g g' : GL (Fin 2) K)
    (h0 : (g : Matrix (Fin 2) (Fin 2) K) 1 0 = (g' : Matrix (Fin 2) (Fin 2) K) 1 0)
    (h1 : (g : Matrix (Fin 2) (Fin 2) K) 1 1 = (g' : Matrix (Fin 2) (Fin 2) K) 1 1)
    (hd : (g : Matrix (Fin 2) (Fin 2) K).det = (g' : Matrix (Fin 2) (Fin 2) K).det) :
    ∃ x : K, Ad3.K.GA.nx K (Multiplicative.ofAdd x) * g = g' := by sorry
