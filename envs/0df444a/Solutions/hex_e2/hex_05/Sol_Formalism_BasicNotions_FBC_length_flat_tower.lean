-- Prove2me | solution 1 for Formalism.BasicNotions.FBC.length_flat_tower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:22:45.483323+00:00
-- url     : https://prove2.me/submissions/6cb27ab9-f3b4-421b-a1c5-20d0c0f290b1

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_d2.hex_71.Def_Formalism_LocalRingCardinality_DataLatDefs
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_77.hex_9f.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_Rerealize
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Theorems.hex_50.hex_a5.Thm_Formalism_BasicNotions_FBC_length_tensor_loc
import Theorems.hex_5e.hex_60.Thm_Formalism_BasicNotions_FBC_length_span_quot
import Theorems.hex_02.hex_df.Thm_Formalism_BasicNotions_FBC_liftBaseChange_injective
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField
noncomputable section
open Formalism Formalism.BasicNotions
open Formalism.BasicNotions.FBC
open TensorProduct IsLocalRing
namespace Formalism.BasicNotions.FBC
theorem _root_.solution {A K O Kf V W ι : Type*} [CommRing A] [IsDomain A] [Field K] [Algebra A K]
    [IsFractionRing A K] (P : Ideal A) [P.IsPrime] [CommRing O] [IsLocalRing O] [Algebra A O]
    [Algebra (Localization.AtPrime P) O] [IsScalarTower A (Localization.AtPrime P) O]
    [IsLocalHom (algebraMap (Localization.AtPrime P) O)] [Module.Flat (Localization.AtPrime P) O]
    [Field Kf] [Algebra O Kf] [Algebra K Kf]
    [Algebra A Kf] [IsScalarTower A O Kf] [IsScalarTower A K Kf]
    [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower A K V]
    [AddCommGroup W] [Module Kf W] [Module O W] [IsScalarTower O Kf W] [Module K W] [IsScalarTower K Kf W]
    [Module A W] [IsScalarTower A O W] [IsScalarTower A K W] [IsScalarTower A Kf W]
    (hO : Function.Injective (algebraMap O Kf)) (φ : V →ₗ[K] W) (b : Basis ι K V)
    (hb : LinearIndependent Kf (φ ∘ b)) (N M : Submodule A V) (hNM : N ≤ M) :
    Module.length O (↥(Submodule.span O (φ '' (M : Set V))) ⧸
        (Submodule.span O (φ '' (N : Set V))).comap (Submodule.span O (φ '' (M : Set V))).subtype) =
      Module.length (Localization.AtPrime P) (LocalizedModule P.primeCompl (↥M ⧸ N.comap M.subtype)) *
        Module.length O (O ⧸ (maximalIdeal (Localization.AtPrime P)).map (algebraMap (Localization.AtPrime P) O)) := by
  have : Module.Flat A O := Module.Flat.trans A (Localization.AtPrime P) O
  rw [← length_tensor_loc P O]
  exact length_span_quot O (φ.restrictScalars A) N M hNM (liftBaseChange_injective hO φ b hb M)
end Formalism.BasicNotions.FBC
