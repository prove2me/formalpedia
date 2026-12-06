-- Prove2me | solution 1 for GlobalTheory.OneMapRef.SplitProj.zak_om_split
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:41:06.753348+00:00
-- url     : https://prove2.me/submissions/d5458d47-3ce6-49f9-aeec-e4da14190507

import Mathlib
import Definitions.hex_f1.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_FWTie
import Definitions.hex_41.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FibExtMarked
import Definitions.hex_c3.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsConjugateModelSameThetaFunctionsStatement
import Definitions.hex_12.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilDatumSplitPlaceReadsThetaClassically
import Definitions.hex_6f.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationSplitSupportProjectsVacuum
import Definitions.hex_6c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MapFinNeg
import Definitions.hex_f5.hex_70.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaKernelOrthonormalFrameInDomainPeriodLinear
import Definitions.hex_b8.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CompletedTensorLatticeStrongApproxOpenCompact
import Definitions.hex_a0.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SymplecticCharacterRealFinitePointsMatch
import Definitions.hex_42.hex_94.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AdelicZakThetaExistsUnique
import Definitions.hex_bc.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaKernelTestFunctionMapLinearInjectiveEquivar
import Definitions.hex_da.hex_66.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SelfDualLatticesAtLevel
import Definitions.hex_bb.hex_31.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_IsLatticeVacuumIffSignedRationalFixed
import Definitions.hex_f9.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LatticeVacuaTensorCorrespondLine
import Definitions.hex_14.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LatOEqHatA
import Definitions.hex_7d.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CompletedTensorLatticeLatticeVacuumTransport
import Definitions.hex_c5.hex_27.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitFinitePointMovesVacuumToProjection
import Theorems.hex_4a.hex_6a.Thm_GlobalTheory_AdTh_SplitClass_projA_smul
import Theorems.hex_9e.hex_fe.Thm_GlobalTheory_Ker_ZakEx_isZak_Th
import Theorems.hex_e6.hex_69.Thm_GlobalTheory_Ker_onBasis_frame_period
import Theorems.hex_c7.hex_ff.Thm_GlobalTheory_OneMapRef_SplitProj_good
import Theorems.hex_c3.hex_b2.Thm_GlobalTheory_OneMapRef_SplitProj_om_th
import Theorems.hex_d9.hex_c8.Thm_GlobalTheory_SW_Base_stdL_mem_Vset
import Theorems.hex_52.hex_db.Thm_GlobalTheory_SW_TensLat_tens_selfDual_semichar_index
import Theorems.hex_f2.hex_c4.Thm_GlobalTheory_SW_TensVac_Good_proj
import Theorems.hex_5d.hex_5d.Thm_GlobalTheory_SW_TensVac_Good_vac
import Theorems.hex_72.hex_fa.Thm_GlobalTheory_SW_TensVac_sb_smul
import Theorems.hex_04.hex_3d.Thm_GlobalTheory_T_exists_conjugateModel_same_thetaFunctions
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff SABMap)
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.OneMapRef GlobalTheory.WeilParts
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.OneMapRef GlobalTheory.OneMapRef.SplitProj
open GlobalTheory.Ker GlobalTheory.AdTh.SplitClass
variable {D : D7} {S T : HSp D}
theorem solution : ∀ (D : D7) (S T : HSp D) (r g : ℕ) (hr : T.rank = r) (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (X : Data D.host.E r) (eT : D.what₂.Tau ≃ X.Ψ) (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ) (idx : Fin g ≃ X.Ψ × Fin r) (hS : IsSet ψ θ S T hr X eT bas), S.SigOK → T.SigOK → ∀ (χS χT : (AE D)ˣ →* Circle) (om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)), IsWeilDatumO ψ S T χS χT om → ∀ w : D.host.E, IsIntegral ℤ w → w + cc w = 1 → GlobalTheory.Ker.IdemTwo w → ∀ Z : Fam T, IsONeg T X.p0 Z → ∀ (LT : Lt D.host.E T.rank) (L : Lt D.host.E r), IsSelfDualC T LT → SelfD X L → GlobalTheory.Ker.IsAA (latW hr L) LT → ∀ (e : AE D) (P : Finset (Pl D.host.E)), IsIdemSum e P → ∀ h ∈ GfC S, SuppAt e S h → ∀ x : (AE D)ˣ, IsDetAt e S h x → ∀ Λ ∈ Vset D.host.E S.rank 1, GlobalTheory.Ker.IsMov (GlobalTheory.Ker.fmtC S h) (stdL D.host.E S.rank) Λ → ∀ v : TF S.rank g, IsVac X bas w (tens (stdL D.host.E S.rank) L) v → ∀ (t : ℂ) (f : WO S T → ℂ), Zak ψ θ hr eT bas idx (frOf hr eT Z) (t • v) f → Zak ψ θ hr eT bas idx (frOf hr eT Z) ((t * (((χT x)⁻¹ : Circle) : ℂ) * ((Real.sqrt (((((Λ ⊓ stdL D.host.E S.rank).toAddSubgroup.addSubgroupOf Λ.toAddSubgroup).index ^ r : ℕ) : ℝ)) : ℝ) : ℂ)) • projA X bas w (tens Λ L) v) (om (h, 1) f) := by
  intro D S T r g hr ψ θ X eT bas idx hS kS kT χS χT om hW w hw hw1 hw2 Z hZ LT L hLT hL hA e P he h _ hsupp x hdet
    Λ hΛ hm v hv t f hf
  subst hr
  obtain ⟨X', m, hq', bas', idx', hs', π, -, hEF, hh, hfr⟩ :=
    GlobalTheory.T.exists_conjugateModel_same_thetaFunctions D S T _ g rfl ψ θ X eT bas idx hS _ (Nat.add_sub_cancel' X.p0_le)
  obtain ⟨hB, hz⟩ := hfr Z
  obtain ⟨-, hz, -⟩ := hz hZ
  replace hB := hB.1 hZ
  replace hEF : ∀ u v, EF X' u v = EF X u v := hEF
  replace hh : ∀ (y : Matrix (Fin S.rank) (Fin T.rank) D.host.E) (φ : TF S.rank g),
    heisG X' bas' y φ = heisG X bas y φ := hh
  have hE : ∀ y : Matrix (Fin S.rank) (Fin T.rank) D.host.E, SW.epsW X' w y = SW.epsW X w y := fun y => by
    simp only [SW.epsW, hEF]
  set C := ctxOf hS.1 hS.2.1 hS.2.2.2.1 X' m hq' bas' idx' hs' with hC
  have hL' : SelfD C.X L := by
    refine ⟨hL.1, fun u => (hL.2 u).trans ?_⟩
    change _ ↔ ∀ y ∈ L, ∃ k : ℤ, EF X' u y = k
    simp only [hEF]
  have hv' : IsVac C.X C.bas w (tens (stdL D.host.E S.rank) L) v := by
    refine ⟨hv.1, hv.2.1, fun y hy => ?_⟩
    change SW.epsW X' _ y • heisG X' bas' y v = v
    rw [hE, hh]
    exact hv.2.2 y hy
  have hp : projA C.X C.bas w (tens Λ L) v = projA X bas w (tens Λ L) v := by
    change projA X' bas' w (tens Λ L) v = _
    simp only [projA, hE, hh]
  have hx := ((onBasis_frame_period D S T C).2 _ hB).2.1
  have g1 := good C hw hw1 hL' hΛ
  obtain ⟨b, hb, -⟩ := g1.vac C.sympl
  have key := om_th C hW kS kT hw hw1 hw2 hB hLT hL' hA he hsupp hdet hΛ hm hv' t
  obtain ⟨-, -, -, -, -, a4⟩ := TensLat.tens_selfDual_semichar_index _ _ C.X C.g C.bas C.idx _ C.sympl C.even _
    hw hw1 L hL' 1 _ hΛ
  have hi : ((Λ ⊓ stdL D.host.E S.rank).toAddSubgroup.addSubgroupOf Λ.toAddSubgroup).index ^ T.rank =
      (tens (stdL D.host.E S.rank) L).relIndex (tens Λ L) := by
    rw [a4 _ (Base.stdL_mem_Vset S.rank 1), ← AddSubgroup.inf_relIndex_left]
    rfl
  rw [← (ZakEx.isZak_Th D S T C _ hx _ (TensVac.sb_smul t hv.1)).2 f ((hz _ _).2 hf),
    projA_smul C.idx C.sympl C.even g1 _ hv.1, smul_smul] at key
  rw [← hz, key, hi, ← hp, Circle.coe_inv, mul_assoc, mul_comm t]
  exact (ZakEx.isZak_Th D S T C _ hx _ (TensVac.sb_smul _ (g1.proj C.idx C.sympl C.even hv.1 hb).1)).1
