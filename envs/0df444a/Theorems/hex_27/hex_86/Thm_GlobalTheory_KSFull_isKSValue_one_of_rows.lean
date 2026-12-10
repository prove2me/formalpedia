-- Prove2me | Theorems.hex_27.hex_86.Thm_GlobalTheory_KSFull_isKSValue_one_of_rows
-- name    : GlobalTheory.KSFull.isKSValue_one_of_rows
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T01:05:58.360645+00:00
-- url     : https://prove2.me/theorems/27864411-6606-5e9d-b9f9-28ab98b1ff97
-- title:
--   KSFull: is KSValue one of rows
-- statement:
--   The KSFull construction uses the is KSValue one of rows property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGroupLiftKodairaSpencerZero.lean#L55-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGroupLiftKodairaSpencerZero.lean#L55-L120

import Mathlib
import Definitions.hex_de.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueIsTanFrameOfIsEmpty
import Definitions.hex_3f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_P22
import Definitions.hex_0d.hex_28.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GrothendieckDeformation_ff6b09ea23de3379
import Definitions.hex_00.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLieCombIffIsCombAt
import Definitions.hex_92.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KodairaSpencerMatrixUnique
import Definitions.hex_60.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KodairaSpencerRowDualEigenvectorMemSpanField
import Definitions.hex_f9.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KodairaSpencerUniqueValueAbelianSchemeField
import Definitions.hex_01.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingActionOfIsGrpPullbackStatement
import Definitions.hex_9b.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolarizationCrystalFormPerfectSelfAnnihilaStatement
import Definitions.hex_8a.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizationCrystalFormAdjointConjActionStatement
import Definitions.hex_6a.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrameTangentVectorsOfIsGrpPullbackStatement
import Definitions.hex_66.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameLiftsBasisDeRhamHomologyModHodgeFiltrationStatement
import Definitions.hex_2e.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsKodairaSpencerValueEndomorphismLiftStatement
import Definitions.hex_0e.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentGroupPullbackEpsilonLiftStatement
import Definitions.hex_1d.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGroupLiftKodairaSpencerZero
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open AlgebraicGeometry CategoryTheory MonObj GlobalTheory.DeRham GlobalTheory.Cris
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.KSFull

theorem GlobalTheory.KSFull.isKSValue_one_of_rows {K : Type} [Field K] {A : Over (Sp K)} [GrpObj A] {A' : Over (Sp (DualNumber K))}
    [GrpObj A'] {i : A.left ⟶ A'.left} (h : IsGrpPullback A A' (GlobalTheory.DeRham.epsRed K) i) (ψ : LinearMap.BilinForm K (HdR A))
    (hiso : ∀ f ∈ Fil A, ∀ g ∈ Fil A, ψ f g = 0) (hlag : ∀ f, (∀ g ∈ Fil A, ψ f g = 0) → f ∈ Fil A)
    (hperf : LinearMap.IsPerfPair ψ) (halt : ψ.IsAlt)
    (hsym : ∀ f g k k', IsFilLift h f k → IsFilLift h g k' → ψ f k' + ψ k g = 0)
    {Ι : Type} [Fintype Ι] {m : Ι → ℕ} (ub : ∀ σ, Fin (m σ) → (epsR K ⟶ A)) (hb : (Σ σ, Fin (m σ)) → HdR A)
    (hl : ∀ k, IsLieImage (hb k) (ub k.1 k.2)) (hspan : Submodule.span K (Set.range hb) ⊔ Fil A = ⊤)
    (P : Ι → Prop) (cj : Ι → Ι) (hcj : ∀ σ, P σ → ¬ P (cj σ))
    (h0 : ∀ k : (Σ σ, Fin (m σ)), ¬ P k.1 → GlobalTheory.FlagTan.IsKSRow h ψ hb k 1)
    (h1 : ∀ k : (Σ σ, Fin (m σ)), P k.1 → ∃ cf w, IsLieComb cf (ub (cj k.1)) w ∧ GlobalTheory.FlagTan.IsKSRow h ψ hb k w) :
    ∀ f ∈ Fil A, IsKSValue h f 1 := by sorry
