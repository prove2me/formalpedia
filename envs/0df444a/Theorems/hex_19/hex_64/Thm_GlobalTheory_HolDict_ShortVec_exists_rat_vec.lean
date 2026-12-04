-- Prove2me | Theorems.hex_19.hex_64.Thm_GlobalTheory_HolDict_ShortVec_exists_rat_vec
-- name    : GlobalTheory.HolDict.ShortVec.exists_rat_vec
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T02:30:14.131592+00:00
-- url     : https://prove2.me/theorems/196436e7-9215-5b64-b658-00750bf3089c
-- title:
--   Short Vec: exists rat vec
-- statement:
--   The Short Vec construction uses the exists rat vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuotientHeightLowerBoundShortIsotropicVector.lean#L137-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuotientHeightLowerBoundShortIsotropicVector.lean#L137-L152

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_cd.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_UnitaryLatticeDenominatorHeightBoundProof
import Definitions.hex_f7.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NormInfSubmultiplicativeLeAdelicHeight
import Definitions.hex_da.hex_37.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AtPlaceIffEqAtTau
import Definitions.hex_60.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientHeightLowerBoundShortIsotropicVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HolDict GlobalTheory.HolDict.ShortVec
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.Pj
open GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D}

theorem GlobalTheory.HolDict.ShortVec.exists_rat_vec {ξ : Fin V.rank → D.host.E} (hξ : IsoVec V ξ) {γ : GA D V} (hγ : γ ∈ GQ V) :
    ∃ η : Fin V.rank → D.host.E, η ≠ 0 ∧ ∀ z ∈ ZI V ξ, ∀ (a u : GA D V) {B : Type} [CommRing B]
      (π : AF D.host.F ⊗[D.host.F] D.host.E →+* B), (fun i => π (incA D (η i))) =
        ((matHom V (γ * (z * a * u))).1.map π).mulVec (((matHom V u⁻¹).1.map π).mulVec
          (((matHom V a⁻¹).1.map π).mulVec fun i => π (incA D (ξ i)))) := by sorry
