-- Prove2me | Theorems.hex_0c.hex_89.Thm_P2M_SheetDecomposition_CovSch_valAt__eq_8873231e113c
-- name    : P2M_SheetDecomposition_CovSch_valAt__eq_8873231e113c
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T14:57:16.217461+00:00
-- url     : https://prove2.me/theorems/0c8912cf-18fb-5e03-8a5c-fa134357cd57
-- title:
--   P2 M Sheet Decomposition Cov Sch val At  eq 8873231e113c: P2 M Sheet Decomposition Cov Sch val At  eq 8873231e113c
-- statement:
--   The P2 M Sheet Decomposition Cov Sch val At  eq 8873231e113c construction uses the P2 M Sheet Decomposition Cov Sch val At  eq 8873231e113c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/CoverRootsSch.lean#L26-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/CoverRootsSch.lean#L26-L28

import Definitions.hex_56.hex_be.Def_Development_WeilBound_CoreStatements_VolumeEquality_RootBranches
import Definitions.hex_81.hex_50.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenPtSpecializesOfSpecializes
import Definitions.hex_ff.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtFractionNoetherianClosed
import Definitions.hex_5c.hex_0b.Def_Development_WeilBound_CoreStatements_VolumeEquality_CoverRootsSch
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition SheetDecomposition.CovSch
open AlgebraicGeometry CategoryTheory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
variable {X Y : Scheme.{0}} {F : Type} [Field F]

theorem P2M_SheetDecomposition_CovSch_valAt__eq_8873231e113c (p : Sp ℂ ⟶ X) (U : X.Opens) (h : centre p ∈ U) (s : Γ(X, U)) : valAt' p U s = val p U h s := by sorry

alias «SheetDecomposition».«CovSch».«valAt'_eq» := P2M_SheetDecomposition_CovSch_valAt__eq_8873231e113c
