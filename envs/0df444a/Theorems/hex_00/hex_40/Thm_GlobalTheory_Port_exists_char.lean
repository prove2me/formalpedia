-- Prove2me | Theorems.hex_00.hex_40.Thm_GlobalTheory_Port_exists_char
-- name    : GlobalTheory.Port.exists_char
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-17T22:50:15.774541+00:00
-- url     : https://prove2.me/theorems/00400bda-e306-5bee-83b4-212c125e6ff2
-- title:
--   Port: exists char
-- statement:
--   The Port construction uses the exists char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/ChiFinOfGlevH.lean#L33-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/ChiFinOfGlevH.lean#L33-L58

import Mathlib
import Definitions.hex_c3.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_MemberChainFormsLevelPrimeEqMember
import Definitions.hex_47.hex_9d.Def_Formalism_LocalToGlobal_HermitianForms_DefsGH
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_b5.hex_89.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_FinIdx
import Definitions.hex_cd.hex_a9.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_NatActRVtupR
import Definitions.hex_95.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ChiFinOfGlevH
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Port
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ChartsLv
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix Formalism.MainNotions.G.CmpJ
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.Port.exists_char {G₀ LL O K : Type} [Group G₀] [Field LL] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]
    [IsFractionRing O K] (emb : LL →+* ℂ) (e : LL →+* K) (χ : G₀ →* ℂˣ) (hrat : ∀ a, ∃ r : LL, emb r = (χ a : ℂ))
    (hfin : ∃ n : ℕ, 0 < n ∧ ∀ a, χ a ^ n = 1) :
    ∃ ψ : G₀ →* Oˣ, ∀ a (r : LL), emb r = (χ a : ℂ) → algebraMap O K (ψ a : O) * e r = 1 := by sorry
