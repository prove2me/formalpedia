-- Prove2me | Theorems.hex_2e.hex_fd.Thm_GroundTheory_Global_hasDirichletDensity_chebotarevSet
-- name    : GroundTheory.Global.hasDirichletDensity_chebotarevSet
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:22:10.07856+00:00
-- url     : https://prove2.me/theorems/2efdecc7-932a-5300-bb14-dc357f85b034
-- title:
--   Global: has Dirichlet Density chebotarev Set
-- statement:
--   The Global construction uses the has Dirichlet Density chebotarev Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/Chebotarev.lean#L198-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/Chebotarev.lean#L198-L237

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

theorem GroundTheory.Global.hasDirichletDensity_chebotarevSet (C : Set Gal(L/K))
    (hC : ∀ σ ∈ C, ∀ τ : Gal(L/K), τ * σ * τ⁻¹ ∈ C) :
    (chebotarevSet C).HasDirichletDensity (Nat.card C / Nat.card Gal(L/K)) := by sorry
