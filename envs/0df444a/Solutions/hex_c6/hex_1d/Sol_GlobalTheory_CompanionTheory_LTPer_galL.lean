-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LTPer.galL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:30:59.909204+00:00
-- url     : https://prove2.me/submissions/a6144507-c8c6-42f4-8142-48004c3115da

import Mathlib
import Definitions.hex_2e.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WBMemLatS
import Definitions.hex_4e.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatSFiniteSpan
import Definitions.hex_55.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdicSumExists
import Definitions.hex_ab.hex_de.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TchNeMulOfPowEq
import Definitions.hex_96.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosurePadicInt
import Definitions.hex_b3.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemFBOfNear
import Theorems.hex_d8.hex_dd.Thm_GlobalTheory_CompanionTheory_LTPer_rB_mem_latS
import Theorems.hex_b3.hex_20.Thm_GlobalTheory_CompanionTheory_LTPer_wB_mem_latS
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_73.hex_55.Thm_GroundTheory_PAdicHodge_gal_smul_algClToBdR
import Theorems.hex_e4.hex_96.Thm_GroundTheory_PAdicHodge_gal_smul_wittToBDeRhamPlus


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory.HeckeGal GlobalTheory.Pst GlobalTheory.TripleGal GlobalTheory.CompanionTheory.LTHodge GlobalTheory.CompanionTheory.LTPer
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LTPer
namespace GlobalTheory.CompanionTheory.LTPer
theorem _root_.solution : ∀ {l : ℕ} [Fact l.Prime] (K' : IntermediateField ℚ_[l] (Om l)) [Normal ℚ_[l] K']
    (g : GQ l), ∀ s ∈ latS K', actB g s ∈ latS K' := by
  intro l _ K' hn g s hs
  have hle : latS K' ≤ (latS K').comap (actB g) := by
    refine (Subring.closure_le).2 ?_
    rintro z (⟨a, rfl⟩ | ⟨x, ⟨hx, hi⟩, rfl⟩)
    · change actB g (wB l a) ∈ latS K'
      have e : actB g (wB l a) = wB l (Formalism.Per6.toBot g • a) :=
        GroundTheory.PAdicHodge.gal_smul_wittToBDeRhamPlus (Formalism.Per6.toBot g) a
      rw [e]
      exact wB_mem_latS K' _
    · change actB g (rB l x) ∈ latS K'
      have e : actB g (rB l x) = rB l (g x) :=
        GroundTheory.PAdicHodge.gal_smul_algClToBdR (Formalism.Per6.toBot g) x
      rw [e]
      refine rB_mem_latS K' ?_ (hi.map ((g : Om l →ₐ[ℚ_[l]] Om l).restrictScalars ℤ_[l]))
      exact (IntermediateField.normal_iff_forall_map_le.1 hn) (g : Om l →ₐ[ℚ_[l]] Om l) ⟨x, hx, rfl⟩
  exact hle hs
end GlobalTheory.CompanionTheory.LTPer
