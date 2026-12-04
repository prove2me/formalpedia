-- Prove2me | Theorems.hex_2c.hex_d4.Thm_Formalism_IndefR_TopMult_toMap_lev
-- name    : Formalism.IndefR.TopMult.toMap_lev
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T21:57:14.622161+00:00
-- url     : https://prove2.me/theorems/2cd4e605-dca5-5212-8d71-7d5c28e8778c
-- title:
--   Top Mult: to Map lev
-- statement:
--   The Top Mult construction uses the to Map lev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/TopMult.lean#L294-L303
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/TopMult.lean#L294-L303

import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_93.hex_c7.Def_Formalism_LocalToGlobal_IndefiniteReal_IsMultMapUnivZero
import Definitions.hex_77.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GinfCSecondCountable
import Definitions.hex_89.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ContinuousSplitInv
import Definitions.hex_64.hex_3e.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedDef
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_IndefiniteReal_TopMult
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.Lev
open scoped TensorProduct InnerProductSpace
open Formalism Formalism.IndefR Formalism.IndefR.TopMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar} (θ : Datum.InfFam D) (M : DSModel V S) (c : CoefA V)
  (pr : c.W →ₗ[ℂ] SmT M →ₗ[ℂ] ℂ)
variable {θ M c pr}
variable {J' : Subgroup (Bridge.Gf V)} {χ' : J' →* ℂˣ} {F : Bridge.Gf V → c.W}
set_option maxHeartbeats 1000000

theorem Formalism.IndefR.TopMult.toMap_lev (hc : c.Is) (hF : F ∈ Bridge.AdForms (Bridge.ratF V) c.coef.ρ J' χ') {J : Set (GA D V)}
    {χ : GA D V → ℂ} (hlev : ∀ k ∈ J, k ∈ GfC V ∧ ∃ hk : (finHom V).rangeRestrict k ∈ J', χ k = χ' ⟨_, hk⟩)
    (t : SmT M) : ∀ k ∈ J, ∀ g, phiF (pr := pr) F t (g * k) = χ k * phiF (pr := pr) F t g := by sorry
