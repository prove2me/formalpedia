-- Prove2me | Theorems.hex_36.hex_f8.Thm_P2M_PositivityTheory_Rg_Sw_HSt_FarP__K_apply_58d4b9ef3dd7
-- name    : P2M_PositivityTheory_Rg_Sw_HSt_FarP__K_apply_58d4b9ef3dd7
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:50:33.492248+00:00
-- url     : https://prove2.me/theorems/36f85284-5159-507a-be96-f21972799284
-- title:
--   P2 M Positivity Theory Rg Sw HSt Far P  K apply 58d4b9ef3dd7: P2 M Positivity Theory Rg Sw HSt Far P  K apply 58d4b9ef3dd7
-- statement:
--   The P2 M Positivity Theory Rg Sw HSt Far P  K apply 58d4b9ef3dd7 construction uses the P2 M Positivity Theory Rg Sw HSt Far P  K apply 58d4b9ef3dd7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/IntegralTsumSupp.lean#L16-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/IntegralTsumSupp.lean#L16-L16

import Definitions.hex_52.hex_b5.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_IsUnitOfInG
import Definitions.hex_60.hex_db.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_IntegralTsumSupp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Set Filter Topology
open scoped NNReal
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.HSt PositivityTheory.Rg.Sw.HSt.FarP
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LVs PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.HSt
variable {m n : ℕ} {e : ℤ} {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {Pp Γ : Subgroup G} {ι : GR n →* G} {s₀ : ℂ} {Ht : G → ℝ≥0} {f : G → ℂ} {U : Set ℂ} {d : Polynomial ℂ}
  {Ê : ℂ → G → ℂ} {t : ℝ}

theorem P2M_PositivityTheory_Rg_Sw_HSt_FarP__K_apply_58d4b9ef3dd7 (k : KR n) : ιK n k = mR (k : GR n) := by sorry

alias «PositivityTheory».«Rg».«Sw».«HSt».«FarP».«ιK_apply» := P2M_PositivityTheory_Rg_Sw_HSt_FarP__K_apply_58d4b9ef3dd7
