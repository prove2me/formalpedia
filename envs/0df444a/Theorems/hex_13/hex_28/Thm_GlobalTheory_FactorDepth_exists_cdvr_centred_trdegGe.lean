-- Prove2me | Theorems.hex_13.hex_28.Thm_GlobalTheory_FactorDepth_exists_cdvr_centred_trdegGe
-- name    : GlobalTheory.FactorDepth.exists_cdvr_centred_trdegGe
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:11:19.602518+00:00
-- url     : https://prove2.me/theorems/132872ad-3a13-51e0-ac06-d517f47b34f5
-- title:
--   Factor Depth: exists cdvr centred trdeg Ge
-- statement:
--   The Factor Depth construction uses the exists cdvr centred trdeg Ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompleteDvrPointLifting.lean#L26-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompleteDvrPointLifting.lean#L26-L88

import Mathlib
import Definitions.hex_90.hex_87.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyValExtOfOverLa
import Definitions.hex_72.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationRingPrimeDominanceStatement
import Definitions.hex_84.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompleteDvrPointLifting
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.FactorDepth
open GlobalTheory GlobalTheory.FactorDepth

theorem GlobalTheory.FactorDepth.exists_cdvr_centred_trdegGe (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
    (X : Scheme.{0}) (s : X ⟶ Sp O) [IsProper s] (K : Type) [Field K] (g : Sp K ⟶ X) [IsPreimmersion g]
    (a : O →+* K) (ha : Function.Injective a) (hg : g ≫ s = spMap a) (d : ℕ)
    (hd : letI := a.toAlgebra; (d : Cardinal) ≤ Algebra.trdeg O K) :
    ∃ (T : CDVR) (yt : Sp T.V ⟶ X) (ψ : K →+* T.Fr) (b : O →+* T.V), IsLocalHom b ∧ yt ≫ s = spMap b ∧
      spMap (algebraMap T.V T.Fr) ≫ yt = spMap ψ ≫ g ∧ TrdegGe (X.residueField (yt (closedPoint T.V))) d := by sorry
