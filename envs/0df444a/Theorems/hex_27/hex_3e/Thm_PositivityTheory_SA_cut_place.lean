-- Prove2me | Theorems.hex_27.hex_3e.Thm_PositivityTheory_SA_cut_place
-- name    : PositivityTheory.SA.cut_place
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:00:09.608367+00:00
-- url     : https://prove2.me/theorems/273e7bf2-a2ff-5118-83e6-f10f7a1e87d2
-- title:
--   SA: cut place
-- statement:
--   The SA construction uses the cut place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/UnitaryDensity/EqTopOfLines.lean#L158-L252
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/UnitaryDensity/EqTopOfLines.lean#L158-L252

import Definitions.hex_76.hex_7c.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_UnitaryDensity_Cayley
import Definitions.hex_1e.hex_6e.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ConstOfGood
import Definitions.hex_6f.hex_26.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_UniqPlugPl
import Definitions.hex_b7.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitaryMatrixEqProdQuasiReflectionsStatement
import Definitions.hex_8d.hex_ea.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_UnitaryDensity_EqTopOfLines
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
open PositivityTheory PositivityTheory.SA
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {J : Matrix (Fin n) (Fin n) E}

theorem PositivityTheory.SA.cut_place (hc : IsCMExt F E σ) (hJ : IsHermND σ Jᵀ) {L : Subgroup (UA σ J)} (hL : HasLines L)
    (hcl : IsClosed (L : Set (UA σ J))) {k : Type} [Field k] [TopologicalSpace k] [IsTopologicalDivisionRing k] [T1Space k]
    (π : AF F →+* k) (j : k → AF F) (cj : Continuous j) (πj : ∀ y, π (j y) = y) (mj : ∀ a y, a * j y = j (π a * y))
    (hd : DenseRange fun q : F => π (algebraMap F (AF F) q)) (g : UA σ J) :
    cutM (j 1) (mat g) ∈ closure (mat '' (L : Set (UA σ J))) := by sorry
