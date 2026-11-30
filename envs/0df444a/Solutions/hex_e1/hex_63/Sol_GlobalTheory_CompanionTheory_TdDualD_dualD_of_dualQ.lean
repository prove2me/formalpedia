-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TdDualD.dualD_of_dualQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:29:59.774762+00:00
-- url     : https://prove2.me/submissions/71c59546-0bde-4dbd-954e-46030bf5b9ac

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d3.hex_f9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ChainRows
import Definitions.hex_f9.hex_33.Def_Development_AutomorphicSpectrum_Definitions_NonGaloisLines_TopLine
import Definitions.hex_7a.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_GoodOAdicCompleteCompactBasisStatement
import Definitions.hex_fc.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_LatticeOpenCompactNhdsBasisStatement
import Definitions.hex_e7.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsAdicCompleteSpanAlgebraMapOfFreeFinite
import Definitions.hex_41.hex_13.Def_ReciprocityTheory_ClassFieldTheory_PadicCompatibleSequences_ExistsPadicIntOfCompatibleSeq
import Definitions.hex_13.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_DualDOfDualQ
import Theorems.hex_54.hex_6b.Thm_GlobalTheory_CompanionTheory_TdDualD_core
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_8c.Thm_GlobalTheory_CNorm_isAdicComplete_of_free_finite
import Theorems.hex_ed.hex_d7.Thm_GlobalTheory_T_goodO_adic_complete_compact_basis
import Theorems.hex_b8.hex_6e.Thm_GlobalTheory_T_lattice_open_compact_nhds_basis


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module GlobalTheory.CompanionTheory.LocDual
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TdDualD
open GlobalTheory.CompanionTheory.LocDual
namespace GlobalTheory.CompanionTheory.TdDualD
theorem _root_.solution : ∀ (D : D7) (l : ℕ) [Fact l.Prime] (K : FinExt l), FinZQ ((D.loc l).PD K) →
    DualQ ((D.loc l).PD K) → DualD ((D.loc l).PD K) := by
  intro D l _ K hF hQ LL _ _ _ O _ _ hG L1 hL1 A A' LA LA' P hP S hBS hSZ c hc H
  obtain ⟨⟨hdom, hdvr, hfrac⟩, -⟩ := id hG
  haveI := hdom
  haveI := hdvr
  haveI := hfrac
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hne : algebraMap O LL ϖ ≠ 0 := fun h =>
    hϖ.ne_zero ((IsFractionRing.injective O LL) (by rw [h, map_zero]))
  obtain ⟨hO, -⟩ := GlobalTheory.T.goodO_adic_complete_compact_basis l LL O hG ϖ hϖ
  obtain ⟨-, hb, -, -, -⟩ := GlobalTheory.T.lattice_open_compact_nhds_basis D l K LL O hG A LA ϖ hϖ
  obtain ⟨-, -, -, hbd', -⟩ := GlobalTheory.T.lattice_open_compact_nhds_basis D l K LL O hG A' LA' ϖ hϖ
  haveI : CompactSpace ↥(GK K) :=
    haveI := K.2
    isCompact_iff_compactSpace.1 (InfiniteGalois.fixingSubgroup_isClosed K.1).isCompact
  haveI : Module.Free O ↥LA.T := LA.free
  haveI : Module.Finite O ↥LA.T := Module.Finite.iff_fg.2 LA.fg
  refine core (Cob := CobO ((D.loc l).PD K) L1) ?_ (fun x hx y hy => (hP.2 y).1 hy x hx) hne
    (GlobalTheory.CNorm.isAdicComplete_of_free_finite _ hO) hb ?_
    (fun r => hF LL O hG A LA ϖ hϖ r (Ip_stable LA ϖ r))
    (fun r => (hQ LL O hG L1 hL1 A A' LA LA' P hP ϖ hϖ r (Ip_stable LA ϖ r) (Ip_stable LA' ϖ r)).2)
    hBS hSZ hc H
  · intro z z' h
    have : (fun x => (Submodule.Quotient.mk (z x) : LL ⧸ L1.T)) =
        fun x => (Submodule.Quotient.mk (z' x) : LL ⧸ L1.T) := by
      funext x
      obtain ⟨a, ha⟩ := h x
      refine (Submodule.Quotient.eq _).2 ?_
      rw [ha, hL1]
      exact ⟨a, rfl⟩
    unfold CobO
    rw [this]
  · intro v
    obtain ⟨n, hn⟩ := hbd' (fun _ => v) continuous_const
    exact ⟨n, hn 1⟩
end GlobalTheory.CompanionTheory.TdDualD
