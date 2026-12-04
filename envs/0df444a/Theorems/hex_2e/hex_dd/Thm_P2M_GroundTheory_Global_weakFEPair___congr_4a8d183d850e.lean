-- Prove2me | Theorems.hex_2e.hex_dd.Thm_P2M_GroundTheory_Global_weakFEPair___congr_4a8d183d850e
-- name    : P2M_GroundTheory_Global_weakFEPair___congr_4a8d183d850e
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:02:35.52984+00:00
-- url     : https://prove2.me/theorems/2eddd72e-7cab-5119-ad40-9dc7bbc44ac6
-- title:
--   P2 M Ground Theory Global weak FEPair   congr 4a8d183d850e: P2 M Ground Theory Global weak FEPair   congr 4a8d183d850e
-- statement:
--   The P2 M Ground Theory Global weak FEPair   congr 4a8d183d850e construction uses the P2 M Ground Theory Global weak FEPair   congr 4a8d183d850e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/TateMain.lean#L131-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/TateMain.lean#L131-L137

import Mathlib
import Definitions.hex_66.hex_71.Def_GroundTheory_GlobalFields_TateThesis_TateThetaDecay
import Definitions.hex_6d.hex_3f.Def_GroundTheory_GlobalFields_TateThesis_ArchCharsUnitary
import Definitions.hex_02.hex_0e.Def_GroundTheory_GlobalFields_TateThesis_TateMain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter MeasureTheory Complex
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup

theorem P2M_GroundTheory_Global_weakFEPair___congr_4a8d183d850e {P Q : WeakFEPair ℂ} (hf : P.f = Q.f) (hg : P.g = Q.g) (hk : P.k = Q.k)
    (hε : P.ε = Q.ε) (hf₀ : P.f₀ = Q.f₀) (hg₀ : P.g₀ = Q.g₀) : P.Λ = Q.Λ := by sorry

alias «GroundTheory».«Global».«weakFEPair_Λ_congr» := P2M_GroundTheory_Global_weakFEPair___congr_4a8d183d850e
