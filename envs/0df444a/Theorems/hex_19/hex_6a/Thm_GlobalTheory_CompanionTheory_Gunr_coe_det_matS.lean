-- Prove2me | Theorems.hex_19.hex_6a.Thm_GlobalTheory_CompanionTheory_Gunr_coe_det_matS
-- name    : GlobalTheory.CompanionTheory.Gunr.coe_det_matS
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T21:22:23.391378+00:00
-- url     : https://prove2.me/theorems/196a76a6-e25a-50e6-977f-bf40124c2e99
-- title:
--   Gunr: coe det mat S
-- statement:
--   The Gunr construction uses the coe det mat S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalMatrixIntegral.lean#L27-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalMatrixIntegral.lean#L27-L35

import Definitions.hex_c6.hex_1c.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_BasisSet
import Definitions.hex_6b.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalMatrixIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Gunr
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain PositivityTheory.PfSWUS.Loc PositivityTheory.SiegelWeilFormula.Gunr
open scoped TensorProduct

theorem GlobalTheory.CompanionTheory.Gunr.coe_det_matS {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
    {v : HeightOneSpectrum (𝓞 F)} (S : Subring (Fv F v ⊗[F] E)) {m : ℕ} (X : Matrix (Fin m) (Fin m) E)
    (hX : ∀ i j, inclR (F := F) (Fv F v) (X i j) ∈ S) :
    (((matS S X hX).det : S) : Fv F v ⊗[F] E) = inclR (F := F) (Fv F v) X.det := by sorry
