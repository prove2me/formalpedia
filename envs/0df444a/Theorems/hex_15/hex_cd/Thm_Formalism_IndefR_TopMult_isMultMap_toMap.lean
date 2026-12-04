-- Prove2me | Theorems.hex_15.hex_cd.Thm_Formalism_IndefR_TopMult_isMultMap_toMap
-- name    : Formalism.IndefR.TopMult.isMultMap_toMap
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T21:57:15.676849+00:00
-- url     : https://prove2.me/theorems/15cde7a7-e1ca-5afc-a13a-53db3c89b35a
-- title:
--   Top Mult: is Mult Map to Map
-- statement:
--   The Top Mult construction uses the is Mult Map to Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/TopMult.lean#L331-L344
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/TopMult.lean#L331-L344

import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_93.hex_c7.Def_Formalism_LocalToGlobal_IndefiniteReal_IsMultMapUnivZero
import Definitions.hex_77.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GinfCSecondCountable
import Definitions.hex_89.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ContinuousSplitInv
import Definitions.hex_64.hex_3e.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedDef
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_IndefiniteReal_TopMult
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm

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
open Classical

theorem Formalism.IndefR.TopMult.isMultMap_toMap (hc : c.Is) (hpr : IsDualPair θ M c pr) (hθ : IsInfFam θ) (hsm : AutFunDefIffSm D)
    (hsig : V.SigOK) (hdef : V.IsDefinite)
    (hani : ∀ (r : ℕ) (C : Matrix (Fin V.rank) (Fin r) D.host.E), ¬ IsIsoFrame V C)
    (hfd : ∀ τ, FiniteDimensional ℂ (M.H τ)) (hU : OpenLev V J' χ') {J : Set (GA D V)} {χ : GA D V → ℂ}
    (hlev : ∀ k ∈ J, k ∈ GfC V ∧ ∃ hk : (finHom V).rangeRestrict k ∈ J', χ k = χ' ⟨_, hk⟩)
    (hF : F ∈ Bridge.AdForms (Bridge.ratF V) c.coef.ρ J' χ') :
    IsMultMap θ M J χ (PiTensorProduct.lift.symm (c.toMap pr F)) := by sorry
