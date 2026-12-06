-- Prove2me | Theorems.hex_02.hex_a4.Thm_GroundTheory_Global_hasDirichletDensity_setOf_exists_arithFrobAt_mem
-- name    : GroundTheory.Global.hasDirichletDensity_setOf_exists_arithFrobAt_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:22:07.106275+00:00
-- url     : https://prove2.me/theorems/02a439a0-08ae-5ec4-8199-fd9390dbc413
-- title:
--   Global: has Dirichlet Density set Of exists arith Frob At mem
-- statement:
--   The Global construction uses the has Dirichlet Density set Of exists arith Frob At mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/Chebotarev.lean#L246-L262
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/Chebotarev.lean#L246-L262

import Mathlib
import Definitions.hex_2d.hex_ed.Def_GroundTheory_GlobalFields_TateThesis_ChebotarevCount
import Definitions.hex_ff.hex_3a.Def_GroundTheory_GlobalFields_TateThesis_ChebotarevAbelian
import Definitions.hex_72.hex_8b.Def_GroundTheory_GlobalFields_TateThesis_DegreeOneDensity
import Definitions.hex_78.hex_e9.Def_GroundTheory_GlobalFields_TateThesis_Chebotarev
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IsDedekindDomain IntermediateField AdeleBaseChange Filter Topology Set
noncomputable section
universe u
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem GroundTheory.Global.hasDirichletDensity_setOf_exists_arithFrobAt_mem (C : Set Gal(L/K))
    (hC : ∀ σ ∈ C, ∀ τ : Gal(L/K), τ * σ * τ⁻¹ ∈ C) :
    {v : HeightOneSpectrum (𝓞 K) | (∀ w : HeightOneSpectrum (𝓞 L), w.asIdeal.LiesOver v.asIdeal →
      w.asIdeal.ramificationIdx (𝓞 K) = 1) ∧ ∃ w : HeightOneSpectrum (𝓞 L),
        w.asIdeal.LiesOver v.asIdeal ∧ arithFrobAt (𝓞 K) Gal(L/K) w.asIdeal ∈ C}.HasDirichletDensity
      (Nat.card C / Nat.card Gal(L/K)) := by sorry
