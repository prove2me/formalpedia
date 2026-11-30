-- Prove2me | Theorems.hex_2a.hex_91.Thm_GlobalTheory_AdmFinite_tensAmb_lTensor
-- name    : GlobalTheory.AdmFinite.tensAmb_lTensor
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:13:00.939221+00:00
-- url     : https://prove2.me/theorems/2a912a03-d832-542e-8f4a-265bf8396c12
-- title:
--   Adm Finite: tens Amb l Tensor
-- statement:
--   The Adm Finite construction uses the tens Amb l Tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ToAmbCoefH1EqCoefAmbToAmb.lean#L158-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ToAmbCoefH1EqCoefAmbToAmb.lean#L158-L166

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_24.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodCoefficientRingPadicIntegersFinExt
import Definitions.hex_64.hex_a9.Def_BuildAid_D3
import Definitions.hex_aa.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ToAmbCoefH1EqCoefAmbToAmb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdmFinite
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
open scoped LaurentSeries PowerSeries
open ReciprocityTheory.Def (Z1 B1 H1)
variable {G : Type} [Group G] [TopologicalSpace G] {LL O : Type} [Field LL] [CommRing O] [Algebra O LL]
    {V : Type} [AddCommGroup V] [Module LL V]
    [Module O V] [IsScalarTower O LL V] {ρ : Representation LL G V}
    [TopologicalSpace V] [ContinuousAdd V] [ContinuousConstSMul LL V]
    (L : Lattice (O := O) ρ) (χ : G →* Oˣ)

theorem GlobalTheory.AdmFinite.tensAmb_lTensor {X X' : Type} [AddCommGroup X] [Module O X] [AddCommGroup X'] [Module O X']
    (f : X →ₗ[O] X') (y : H1tw L χ ⊗[O] X) :
    tensAmb L χ X' (f.lTensor _ y) = coefAmb χ (latRep L) f (tensAmb L χ X y) := by sorry
