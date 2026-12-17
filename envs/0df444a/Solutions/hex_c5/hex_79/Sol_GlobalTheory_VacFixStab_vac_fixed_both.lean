-- Prove2me | solution 1 for GlobalTheory.VacFixStab.vac_fixed_both
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:44:31.785889+00:00
-- url     : https://prove2.me/submissions/27786497-0718-4175-8510-a01dcd0fee83

import Mathlib
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_8d.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TmulMemLocId
import Definitions.hex_53.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneHermitianIdealCoprimeStatement
import Definitions.hex_61.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneSkewIdealCoprimeStatement
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_e3.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceSplitOrInert
import Definitions.hex_0e.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceBothStabilisersFixVacuumStatement
import Definitions.hex_a3.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceStabilizerFixesVacuumLeftStatement
import Definitions.hex_43.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedSphericalVacuumFixedStatement
import Definitions.hex_a5.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedSphericalVacuumFixedDualStatement
import Definitions.hex_e0.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedVacuumFixedByStabilizer
import Theorems.hex_4e.hex_3e.Thm_GlobalTheory_VacFixStab_mem_KAt_of_isStab
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_0a.hex_97.Thm_Formalism_FrobeniusOrbits_Eta_split_or_inert
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_aa.hex_05.Thm_GlobalTheory_InertSph_one_mem_KAt
import Theorems.hex_14.hex_62.Thm_GlobalTheory_KFinLoc_split_or_inert
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac
import Theorems.hex_15.hex_de.Thm_GlobalTheory_PtTie_PtTieF_base
import Theorems.hex_56.hex_45.Thm_GlobalTheory_PtTie_SecTieF_base
import Theorems.hex_19.hex_9c.Thm_GlobalTheory_T_inertPlace_stabilizer_fixes_vacuum_left
import Theorems.hex_30.hex_41.Thm_GlobalTheory_T_inert_place_both_stabilisers_fix_vacuum
import Theorems.hex_71.hex_03.Thm_GlobalTheory_T_unramified_spherical_vacuum_fixed
import Theorems.hex_fe.hex_76.Thm_GlobalTheory_T_unramified_spherical_vacuum_fixed_dual


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.UnrEuler GlobalTheory.LocIdeal
open GlobalTheory.Doubling (absE)
open Formalism.L2.Host (aboveF)
open scoped Classical
noncomputable section
namespace GlobalTheory.VacFixStab
theorem _root_.solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
    (B : Base F E) {a a' : ℕ} (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W),
    IsTriple B G X om om' → ∀ v : Pl F, v ∉ X.T →
    (∀ K : Subgroup (UA σ G.V.J), IsStab B K → ∀ k ∈ KAt K (evFin F v),
      Acts (evFin F v) (om (k, 1)) (G.M.vac v) (G.M.vac v)) ∧
    (∀ K : Subgroup (UA σ G.V'.J), IsStab B K → ∀ k ∈ KAt K (evFin F v),
      Acts (evFin F v) (om' (k, 1)) (G.M'.vac v) (G.M'.vac v)) := by
  intro F E _ _ _ _ _ σ B a a' G X om om' hT v hv
  rcases GlobalTheory.KFinLoc.split_or_inert F E σ B hT.base v with hs | ⟨w, hw⟩
  · exact ⟨fun K hK k hk => GlobalTheory.T.unramified_spherical_vacuum_fixed F E σ B a a' G X om om' hT v hs hv k (GlobalTheory.VacFixStab.mem_KAt_of_isStab B hK hk),
      fun K hK k hk => GlobalTheory.T.unramified_spherical_vacuum_fixed_dual F E σ B a a' G X om om' hT v hs hv k (GlobalTheory.VacFixStab.mem_KAt_of_isStab B hK hk)⟩
  · exact ⟨fun K hK k hk => GlobalTheory.T.inert_place_both_stabilisers_fix_vacuum F E σ B a a' G X om om' hT v w hw hv k
        (GlobalTheory.VacFixStab.mem_KAt_of_isStab B hK hk) 1 (GlobalTheory.InertSph.one_mem_KAt σ G.W v),
      fun K hK k hk => GlobalTheory.T.inertPlace_stabilizer_fixes_vacuum_left F E σ B a a' G X om om' hT v w hw hv k (GlobalTheory.VacFixStab.mem_KAt_of_isStab B hK hk)⟩
end GlobalTheory.VacFixStab
