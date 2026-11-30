-- Prove2me | Theorems.hex_3a.hex_fb.Thm_Formalism_L2_Host_NGalChrTied_psiChoice
-- name    : Formalism.L2.Host.NGalChrTied.psiChoice
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T18:21:56.187058+00:00
-- url     : https://prove2.me/theorems/3afb3fe4-3d67-5b74-bf0b-a21d2fe110fb
-- title:
--   NGal Chr Tied: psi Choice
-- statement:
--   The NGal Chr Tied construction uses the psi Choice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/UnitaryNorms/CharGal.lean#L136-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/UnitaryNorms/CharGal.lean#L136-L162

import Definitions.hex_21.hex_f1.Def_Formalism_LocalRingCardinality_DataNChTie
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_bc.hex_e0.Def_Formalism_LocalToGlobal_UnitaryNorms_CharGal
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
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR
open Formalism Formalism.L2 Formalism.L2.Host
open Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.ConjugateSelfDual ReciprocityTheory.Gal

theorem Formalism.L2.Host.NGalChrTied.psiChoice {D : D7} {C : CharFrame D} {nch : NChoice D} {Tp : TupTied D C nch} (T : NGalChrTied D C nch Tp)
    (h : NChTie D nch) (a : D.nd.Loc) (v : PlE D.host) (hQ : v ∉ nch.Q (D.nd.w a))
    (hl : v ∉ placesOver D.host.E (D.what₂.places.resChar (D.nd.w a)))
    (B : ValuationSubring D.nd.Om) (σ : Formalism.ConjugateSelfDual.G D.host.E D.nd.Om) (hB : IsPlaceOver (F := D.host.E) B v)
    (hσ : IsFrob (F := D.host.E) B (normV v) σ) (y : D.what₂.LL)
    (hy : D.what₂.embLL y = (((Tp.psi (D.nd.w a)).val v)⁻¹ : ℂˣ).1) :
    nch.embW (D.nd.w a) y = algebraMap (nch.Oe (D.nd.w a)) (FractionRing (nch.Oe (D.nd.w a)))
      (algebraMap (D.ntw.Ok (nch.twI (D.nd.w a)) (nch.k' (D.nd.w a))) (nch.Oe (D.nd.w a))
      ((nch.psi' (D.nd.w a) (D.ntw.art (nch.twI (D.nd.w a)) (nch.Q (D.nd.w a)) σ) :
        (D.ntw.Ok (nch.twI (D.nd.w a)) (nch.k' (D.nd.w a)))ˣ) : D.ntw.Ok (nch.twI (D.nd.w a)) (nch.k' (D.nd.w a)))) := by sorry
