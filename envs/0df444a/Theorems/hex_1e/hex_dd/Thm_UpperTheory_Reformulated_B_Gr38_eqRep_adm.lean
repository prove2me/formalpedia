-- Prove2me | Theorems.hex_1e.hex_dd.Thm_UpperTheory_Reformulated_B_Gr38_eqRep_adm
-- name    : UpperTheory.Reformulated.B.Gr38.eqRep_adm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:30:34.089266+00:00
-- url     : https://prove2.me/theorems/1edd4ad3-6b55-5008-8bdf-5fdbacfd3324
-- title:
--   Gr38: eq Rep adm
-- statement:
--   The Gr38 construction uses the eq Rep adm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/AutTranslate.lean#L238-L296
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/AutTranslate.lean#L238-L296

import Mathlib
import Definitions.hex_21.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SmoothPartStable
import Definitions.hex_6a.hex_3a.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsIsOpenIsCompactSubgroupFiniteAdelicUnitary
import Definitions.hex_58.hex_8b.Def_Development_AutomorphicArithmetic_DivisorFrames_FiniteDimensionalAutomorphicFormsUnitaryOfTypeLe
import Definitions.hex_72.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NontrivialOfNeBot
import Definitions.hex_d8.hex_5e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_MemISupIrreducibleOfAdmissibleUnitary
import Definitions.hex_bb.hex_9d.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_AutTranslate
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.Gr38.eqRep_adm :
    ∀ {E : Type} [inst : Field E] [inst_1 : NumberField E] [inst_2 : NumberField.IsCMField E] {n : ℕ} {S : Type}
      [inst_3 : AddCommGroup S] [inst_4 : _root_.Module ℂ S] [FiniteDimensional ℂ S]
      (ρ : Representation ℂ (↥(GlobalTheory.UnitaryBC.infU E n)) S) (f : ↥(UpperTheory.Reformulated.B.Gr38.eqForms ρ)),
      ∃ (K : Subgroup ↥(GlobalTheory.UnitaryBC.finU E n)),
        (∀ k ∈ K,
            ((UpperTheory.Reformulated.B.Gr38.eqRep ρ :
                            ↥(GlobalTheory.UnitaryBC.finU E n) → ↥(UpperTheory.Reformulated.B.Gr38.eqForms ρ) →ₗ[ℂ] ↥(UpperTheory.Reformulated.B.Gr38.eqForms ρ))
                          k :
                  ↥(UpperTheory.Reformulated.B.Gr38.eqForms ρ) → ↥(UpperTheory.Reformulated.B.Gr38.eqForms ρ))
                f =
              f) ∧
          FiniteDimensional ℂ ↥(GlobalTheory.PRep.fixed (UpperTheory.Reformulated.B.Gr38.eqRep ρ) K) ∧
            ∀ (w : ↥(UpperTheory.Reformulated.B.Gr38.eqForms ρ)),
              (Set.range fun (k : ↥K) ↦
                  ((UpperTheory.Reformulated.B.Gr38.eqRep ρ :
                                ↥(GlobalTheory.UnitaryBC.finU E n) → ↥(UpperTheory.Reformulated.B.Gr38.eqForms ρ) →ₗ[ℂ] ↥(UpperTheory.Reformulated.B.Gr38.eqForms ρ))
                        (↑k : ↥(GlobalTheory.UnitaryBC.finU E n)) :
                      ↥(UpperTheory.Reformulated.B.Gr38.eqForms ρ) → ↥(UpperTheory.Reformulated.B.Gr38.eqForms ρ))
                    w).Finite := by sorry
