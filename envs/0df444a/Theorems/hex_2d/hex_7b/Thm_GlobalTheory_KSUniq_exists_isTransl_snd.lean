-- Prove2me | Theorems.hex_2d.hex_7b.Thm_GlobalTheory_KSUniq_exists_isTransl_snd
-- name    : GlobalTheory.KSUniq.exists_isTransl_snd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:33:24.356528+00:00
-- url     : https://prove2.me/theorems/2d7bc116-f1dd-59ed-993f-dfaa1c19a93e
-- title:
--   KSUniq: exists is Transl snd
-- statement:
--   The KSUniq construction uses the exists is Transl snd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPolAVInterior.lean#L26-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPolAVInterior.lean#L26-L53

import Mathlib
import Definitions.hex_53.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueCoeffAffine
import Definitions.hex_6b.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechGluingOfKodairaSpencerRelation
import Definitions.hex_fb.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTranslateOfTangentVectorFibreToGroupScheme
import Definitions.hex_01.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTangentOfFibrePullbackTangentAtChart
import Definitions.hex_ee.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupPullbackTangentVectorsCompat
import Definitions.hex_b6.hex_39.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LogDerivativePrincipalPolarisationIndependent
import Definitions.hex_ef.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPolAVPullbackOfIsLocalRing
import Definitions.hex_7d.hex_36.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DenseInterior_23def473f6482931
import Definitions.hex_d2.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolAVInterior
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_83.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_F_evalPt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open scoped CategoryTheory.Obj
open GlobalTheory.KS
open TrivSqZeroExt (inl inr)
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KSUniq
variable {K : Type} [Field K]

theorem GlobalTheory.KSUniq.exists_isTransl_snd {A : Over (Sp K)} [GrpObj A] [IsCommMonObj A] {u : epsR K ⟶ A} (hu : IsTangent u)
    {dd : ∀ O : A.left.Opens, Γ(A.left, O) → Γ(A.left, O)} (hd : IsInvDer u dd) {S : Type} [CommRing S]
    (ψ : K →+* S) (x : Sp S ⟶ A.left) (hx : x ≫ A.hom = spMap ψ) :
    ∃ w, GlobalTheory.CechKS.IsTransl ψ x u w ∧ ∀ (O : A.left.Opens) (h : ⊤ ≤ x ⁻¹ᵁ O) (f : Γ(A.left, O)),
      (valR w O f).snd = GlobalTheory.TangentOrigin.evalPt x O h (dd O f) := by sorry
