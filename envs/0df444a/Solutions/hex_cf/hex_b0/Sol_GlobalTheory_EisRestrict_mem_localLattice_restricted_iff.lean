-- Prove2me | solution 1 for GlobalTheory.EisRestrict.mem_localLattice_restricted_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T06:09:45.006892+00:00
-- url     : https://prove2.me/submissions/4005466e-cf31-4a1d-8b8c-b5c1cf2b5a02

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_5c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLineReps
import Definitions.hex_fd.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLatticeZeroTorus
import Definitions.hex_fe.hex_8f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsConstAlongSingleton_e9345436ce1f836b
import Definitions.hex_98.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictedLocalLatticeMembership
import Theorems.hex_42.hex_0d.Thm_P2M_GlobalTheory_EisRestrict_LatLocPre___crd_5a58e07d816f
import Theorems.hex_8a.hex_d6.Thm_GlobalTheory_EisRestrict_LatLocPre_Q_mul_P
import Theorems.hex_bd.hex_75.Thm_GlobalTheory_EisRestrict_LatLocPre_prj_mem_L
import Theorems.hex_9c.hex_92.Thm_GlobalTheory_EisRestrict_LatLocPre_map_mulVec_mem_latLoc
import Theorems.hex_57.hex_aa.Thm_GlobalTheory_EisRestrict_mem_lattice_zeroTorus
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_ef.hex_0e.Thm_P2M_GlobalTheory_EisRestrict___apply_a494bc119274
import Theorems.hex_e2.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_I2_TiledBoundaries_mem_lattice_zeroTorus


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes GlobalTheory.EisRestrict
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.EisRestrict
open LatLocPre
namespace GlobalTheory.EisRestrict
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ)
    (J : Matrix (Fin n) (Fin n) E) (r : ℕ) (X Y : Matrix (Fin n) (Fin (r + 1)) E),
    IsCMExt F E σ → IsHermND σ J → IsWittFrame σ J X Y →
    ∀ (L : Submodule (𝓞 E) (Fin n → E)) (a : GL (Fin n) (AF F ⊗[F] E)), GlobalTheory.EisLine.IsAdapted σ J X Y L a →
    ∀ (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) (u : Fin (dim σ J X Y) → Fv F v ⊗[F] E),
      u ∈ latLoc F (L0 σ J X Y L) v ↔ (P σ J X Y).map (inclR (F := F) (Fv F v)) *ᵥ u ∈ latLoc F L v := by
  intro F E _ _ _ _ _ σ n J r X Y h hJ hW L a hA v u
  constructor
  · exact map_mulVec_mem_latLoc _ (fun x hx => (mem_lattice_zeroTorus σ J X Y).1 hx)
  · intro hu
    have h1 := map_mulVec_mem_latLoc (L' := L0 σ J X Y L) (LinearMap.toMatrix' (crd σ J X Y h hJ hW))
      (fun x hx => by
        rw [mem_lattice_zeroTorus, LinearMap.toMatrix'_mulVec, ← ι_apply, ι_crd]
        exact prj_mem_L hA hx) hu
    rwa [Matrix.mulVec_mulVec, ← Matrix.map_mul, Q_mul_P, Matrix.map_one _ (map_zero _) (map_one _),
      Matrix.one_mulVec] at h1
end GlobalTheory.EisRestrict
