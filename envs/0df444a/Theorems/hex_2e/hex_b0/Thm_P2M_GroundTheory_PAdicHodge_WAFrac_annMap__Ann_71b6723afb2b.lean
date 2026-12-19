-- Prove2me | Theorems.hex_2e.hex_b0.Thm_P2M_GroundTheory_PAdicHodge_WAFrac_annMap__Ann_71b6723afb2b
-- name    : P2M_GroundTheory_PAdicHodge_WAFrac_annMap__Ann_71b6723afb2b
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-19T00:09:24.659481+00:00
-- url     : https://prove2.me/theorems/2eb0959d-1916-5454-b638-93b46ec6cb3d
-- title:
--   P2 M Ground Theory PAdic Hodge WAFrac ann Map  Ann 71b6723afb2b: P2 M Ground Theory PAdic Hodge WAFrac ann Map  Ann 71b6723afb2b
-- statement:
--   The P2 M Ground Theory PAdic Hodge WAFrac ann Map  Ann 71b6723afb2b construction uses the P2 M Ground Theory PAdic Hodge WAFrac ann Map  Ann 71b6723afb2b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracHelp.lean#L46-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracHelp.lean#L46-L52

import Mathlib
import Definitions.hex_e0.hex_d9.Def_GroundTheory_PAdicHodge_WAFracFrobAnn
import Definitions.hex_7d.hex_16.Def_GroundTheory_PAdicHodge_WAFracAnnPt
import Definitions.hex_36.hex_df.Def_GroundTheory_PAdicHodge_WAFracOrbit
import Definitions.hex_f6.hex_6a.Def_GroundTheory_PAdicHodge_WAFracHelp
import Theorems.hex_6e.hex_85.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_frob

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.WAFrac
open Laurent Filter Topology UniformSpace
open _root_.WittVector WittTilt WAEval TeichLift PhiGamma ACris WAPeriodT
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝔽" => frob ℂ_[p] p
variable {ρ0 : Set.Ioo (0 : ℝ) 1} {σ0 : Set.Ioc (0 : ℝ) ρ0}

theorem P2M_GroundTheory_PAdicHodge_WAFrac_annMap__Ann_71b6723afb2b {K : IntermediateField ℚ_[p] (PadicAlgCl p)} (σ : Gal(PadicAlgCl p/K)) (P : (𝓣).Pt) :
    (galIso σ).annMap ((𝓣).ξAnn (ρ0 := ρ0) (σ0 := σ0) P.1) = (𝓣).ξAnn (galPt σ P).1 := by sorry

alias «GroundTheory».«PAdicHodge».«WAFrac».«annMap_ξAnn» := P2M_GroundTheory_PAdicHodge_WAFrac_annMap__Ann_71b6723afb2b
