-- Prove2me | Theorems.hex_35.hex_e6.Thm_GlobalTheory_TypeRec_TwistInert_inePol_inert
-- name    : GlobalTheory.TypeRec.TwistInert.inePol_inert
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T05:41:42.274493+00:00
-- url     : https://prove2.me/theorems/35e6b925-329e-5c03-8db8-c07aef6dba66
-- title:
--   Twist Inert: ine Pol inert
-- statement:
--   The Twist Inert construction uses the ine Pol inert property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ValuationLtOneIffTendsto.lean#L112-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ValuationLtOneIffTendsto.lean#L112-L133

import Mathlib
import Definitions.hex_73.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsComp
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_87.hex_b5.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_TypesDefs
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_24.hex_89.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsSplitPlace
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TraceEqSumLocalTracesAbovePrime
import Definitions.hex_b1.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValuationLtOneIffTendsto
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.TypeRec GlobalTheory.GLq GlobalTheory.GLp GlobalTheory.SerSys
attribute [local instance] GlobalTheory.TypeRec.factG
open GlobalTheory GlobalTheory.TypeRec GlobalTheory.TypeRec.TwistInert
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open Filter Topology ValuativeRel GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL

theorem GlobalTheory.TypeRec.TwistInert.inePol_inert : ∀ (hL : GlobalTheory.Published.LocalLanglandsGL) (D : D7) (T : GlobalTheory.RowTie.WDTie D.nd D.naut) (I : Ident D) (rc : GlobalTheory.SerSys.Corr D), IsRc hL T I rc → ∀ (k : Fin 2) (v : D.nd.PlG k) (ρ : Supp.GLRep (D.host.g k)) (hs : GlobalTheory.PRep.IsSmooth ρ.2.ρ) (hi : ρ.2.ρ.IsIrreducible) (x : GlobalTheory.LocGL.IrrGL ℚ_[D.host.g k]), (GlobalTheory.LocGL.IrrGL.of ρ.2.ρ hs hi).Inert x → D.naut.inePol (rc k v ρ.1 ρ.2) (D.ntypes.tg k v) = D.naut.inePol (rc k v x.1 (Rep.of x.rep)) (D.ntypes.tg k v) := by sorry
