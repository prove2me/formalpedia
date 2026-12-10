-- Prove2me | Theorems.hex_43.hex_a4.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_CoreGL_Rg_levi_keeps_925aad314a68
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_CoreGL_Rg_levi_keeps_925aad314a68
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-09T19:36:10.79947+00:00
-- url     : https://prove2.me/theorems/43a44c62-4683-5538-9542-46ba6e6f3bb2
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Levi Part Core GL Rg levi keeps 925aad314a68: P2 M Global Theory Companion Theory Hypotheses  Levi Part Core GL Rg levi keeps 925aad314a68
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Levi Part Core GL Rg levi keeps 925aad314a68 construction uses the P2 M Global Theory Companion Theory Hypotheses  Levi Part Core GL Rg levi keeps 925aad314a68 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ConstantTermFiniteness/CuspidalConstantTerms/FiniteSlicesGlPart.lean#L53-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ConstantTermFiniteness/CuspidalConstantTerms/FiniteSlicesGlPart.lean#L53-L66

import Mathlib
import Definitions.hex_9d.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteDimensionalOfSlices
import Definitions.hex_ec.hex_c9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__InjectiveOfIsBlockEmb_fa78b752f488469b
import Definitions.hex_6e.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockEmb
import Definitions.hex_26.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockEmbNormalises
import Definitions.hex_bc.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaxCompactBlockLeviSecond
import Definitions.hex_0c.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormBlockEmbLeftInvariant
import Definitions.hex_12.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousOfIsBlockEmb
import Definitions.hex_c6.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KinfFinite
import Definitions.hex_e1.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspBlockConstantTermVanishing
import Definitions.hex_75.hex_f7.Def_Development_WeilBound_RepresentationTheoryGL_ConstantTermFiniteness_CuspidalConstantTerms_IsCuspidalCompBlockEmb
import Definitions.hex_a6.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulVecInv
import Definitions.hex_a7.hex_38.Def_Development_WeilBound_RepresentationTheoryGL_ConstantTermFiniteness_CuspidalConstantTerms_EnvRepAllInjective
import Definitions.hex_f7.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsMaxCompactRealPointsOfOrthonormalFramesStatement
import Definitions.hex_8b.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLieOneParameterIsRealOneParamSubgroupAdelStatement
import Definitions.hex_a5.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FrameFamilyCompactRepresentation
import Definitions.hex_1f.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InvariantOfLieOneLEqZero
import Definitions.hex_49.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CofiniteOfCapelliMonicStatement
import Definitions.hex_ce.hex_21.Def_Development_WeilBound_HeckeVectors_SmoothVectors_ContinuousUnits_LocInCompT
import Definitions.hex_6b.hex_80.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsBlockPointStatement
import Definitions.hex_8b.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_UnitaryAdelicUnipotentLiftStatement
import Definitions.hex_80.hex_82.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_DerEndMemLeftInv
import Definitions.hex_f3.hex_27.Def_GroundTheory_PAdicHodge_NormalizedTrace
import Definitions.hex_85.hex_e5.Def_Development_WeilBound_RepresentationTheoryGL_ConstantTermFiniteness_CuspidalConstantTerms_FiniteSlicesGlPart
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
noncomputable section
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.CoreGL GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.CoreGL.Rg
open GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart
open GlobalTheory.UAut GlobalTheory.AdelicU GlobalTheory.SiegelSet

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_CoreGL_Rg_levi_keeps_925aad314a68 {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
    {J : Matrix (Fin n) (Fin n) E} {r : ℕ} {X Y : Matrix (Fin n) (Fin r) E} {T : Finset (Fin r)} {m : GAd σ J}
    (hm : m ∈ levi σ J X Y T) (k : Fin r) (hk : k ∈ T) (y : Fin n → AF F ⊗[F] E) :
    y ∈ colSpan F X {i | i ≤ k} ↔ (matHom _ σ J m).1 *ᵥ y ∈ colSpan F X {i | i ≤ k} := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«LeviPart».«CoreGL».«Rg».«levi_keeps» := P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_CoreGL_Rg_levi_keeps_925aad314a68
