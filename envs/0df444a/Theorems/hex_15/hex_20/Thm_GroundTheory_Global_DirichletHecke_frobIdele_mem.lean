-- Prove2me | Theorems.hex_15.hex_20.Thm_GroundTheory_Global_DirichletHecke_frobIdele_mem
-- name    : GroundTheory.Global.DirichletHecke.frobIdele_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T09:15:29.787647+00:00
-- url     : https://prove2.me/theorems/1520802d-3e0a-5a71-9907-f45000f3391c
-- title:
--   Dirichlet Hecke: frob Idele mem
-- statement:
--   The Dirichlet Hecke construction uses the frob Idele mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/DirichletHeckeLocal.lean#L151-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/DirichletHeckeLocal.lean#L151-L164

import Mathlib
import Definitions.hex_b5.hex_6f.Def_GroundTheory_GlobalFields_AnalyticClassNumber_DirichletHeckeDefs
import Definitions.hex_28.hex_8e.Def_GroundTheory_GlobalFields_AnalyticClassNumber_DirichletHeckeLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField IdeleGroup Topology
open scoped GroundTheory.LocalField.Abstract
noncomputable section
open GroundTheory.Global.DirichletHecke
open _root_.GroundTheory.Global.Cyclotomic GroundTheory.LocalField.Abstract RationalSymbol
variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)

theorem GroundTheory.Global.DirichletHecke.frobIdele_mem (v : HeightOneSpectrum (𝓞 ℚ)) :
    (diagonal ℚ (primeRat v))⁻¹ * finiteEmbedding v (uniformizer v) ∈
      RationalIdeles.positiveSubgroup := by sorry
