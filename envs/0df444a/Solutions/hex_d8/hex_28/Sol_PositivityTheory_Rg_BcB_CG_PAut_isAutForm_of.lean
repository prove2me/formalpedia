-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.CG.PAut.isAutForm_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T05:41:07.03879+00:00
-- url     : https://prove2.me/submissions/3c35a33a-2e09-4753-a5c0-172363d8748a

import Definitions.hex_9f.hex_e3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_CompatFub
import Definitions.hex_08.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_InfinitesimalCharacterGL_BridgeSt
import Definitions.hex_65.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CenterActsByScalarOnEigenformsStatement
import Definitions.hex_d3.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactConjugateRationalEntriesBounded
import Definitions.hex_71.hex_26.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PFinInvMulInfGL
import Theorems.hex_bd.hex_5c.Thm_PositivityTheory_Rg_BcB_CG_PAut_zfin_of
import Theorems.hex_c2.hex_13.Thm_PositivityTheory_Rg_BcB_CG_PAut_kfin_of
import Theorems.hex_26.hex_f3.Thm_PositivityTheory_Rg_BcB_CG_PAut_level_of
import Theorems.hex_8d.hex_b3.Thm_PositivityTheory_Rg_BcB_CG_PAut_hasInf_single
import Theorems.hex_a5.hex_ac.Thm_Formalism_L2_DIV_DivClauses_height
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf finH TypeH)
open PositivityTheory.RgBcC.Bridge (along BridgeSt)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.CG.PAut
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}
namespace PositivityTheory.Rg.BcB.CG.PAut
theorem _root_.solution (hB : BridgeSt) (φ : Sm E a) (K : Subgroup (GL (Fin a) (Af E)))
    (hK : IsOpen (K : Set (GL (Fin a) (Af E)))) (W : Submodule ℂ (Kinf E a → ℂ)) [FiniteDimensional ℂ W]
    (χ : InfinitePlace E → Inf a) (hl : ∀ γ g, φ.1 (ratGL E a γ * g) = φ.1 g)
    (hk : ∀ u ∈ K, ∀ z, φ.1 (z * finGL E a u) = φ.1 z)
    (hw : ∀ z, (fun k : Kinf E a => φ.1 (z * infGL E a (Unitary.toUnits k))) ∈ W)
    (he : ∀ v g, IsEig (χ v) (along v g φ.1))
    (hg : ∀ z, ∃ (C : ℝ) (M : ℕ), ∀ y, ‖φ.1 (z * infGL E a y)‖ ≤ C * height y ^ M) : IsAutForm φ :=
  ⟨hl, level_of φ K hK hk, kfin_of φ W hw,
    zfin_of φ _ fun τ u => (hasInf_single hB χ φ he τ).2 u φ (Submodule.mem_span_singleton_self φ), hg⟩
end PositivityTheory.Rg.BcB.CG.PAut
