-- Prove2me | solution 1 for GlobalTheory.T.thetaChain_level_properties
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:09:57.656617+00:00
-- url     : https://prove2.me/submissions/5779203f-e17e-41f6-bff7-f37351079b50

import Mathlib
import Definitions.hex_c9.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaChainLevelProperties
import Definitions.hex_f2.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChainParSucc
import Definitions.hex_ab.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaChainLevelPropertiesStatement
import Theorems.hex_0b.hex_0f.Thm_GlobalTheory_AutFunCompare_mapH_extH_zero
import Theorems.hex_d3.hex_29.Thm_GlobalTheory_ChainOnto_LevelFacts_emb_mem_GfC
import Theorems.hex_a7.hex_84.Thm_GlobalTheory_ChainOnto_LevelFacts_finE_mem_St
import Theorems.hex_01.hex_70.Thm_GlobalTheory_ChainOnto_LevelFacts_levChi_mul
import Theorems.hex_36.hex_c9.Thm_GlobalTheory_ChainOnto_LevelFacts_levChi_norm
import Theorems.hex_5a.hex_03.Thm_GlobalTheory_ChainOnto_LevelFacts_mem_levG_of_red
import Theorems.hex_48.hex_17.Thm_GlobalTheory_T_exists_open_principal_congruence_finitely_many_primes
import Theorems.hex_29.hex_eb.Thm_GlobalTheory_T_finitePart_mem_frameStabilizer_iff_local_stabilizer
import Theorems.hex_7a.hex_44.Thm_GlobalTheory_T_latticeReduction_eq_one_of_local_component_one
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
namespace GlobalTheory.AdelicU
open scoped TensorProduct NNReal
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapU mapH extH diagH)
open GlobalTheory.AutFunCompare (HA_ext mapH_extH_self mapH_extH_zero continuous_mapH continuous_extH evW sgW sgW_mul)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
end GlobalTheory.AdelicU
end
end
section
noncomputable section
namespace GlobalTheory.AdelicU
open scoped TensorProduct NNReal
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapU mapH extH diagH)
open GlobalTheory.AutFunCompare (HA_ext mapH_extH_self mapH_extH_zero continuous_mapH continuous_extH evW sgW sgW_mul)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
section Lemmas
omit [NumberField E]
end Lemmas
end GlobalTheory.AdelicU
end
end
section
noncomputable section
namespace GlobalTheory.AdelicU
open scoped TensorProduct NNReal
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapU mapH extH diagH)
open GlobalTheory.AutFunCompare (HA_ext mapH_extH_self mapH_extH_zero continuous_mapH continuous_extH evW sgW sgW_mul)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
section Lemmas
omit [NumberField E]
end Lemmas
end GlobalTheory.AdelicU
end
end
section
noncomputable section
namespace GlobalTheory.AdelicU
open scoped TensorProduct NNReal
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapU mapH extH diagH)
open GlobalTheory.AutFunCompare (HA_ext mapH_extH_self mapH_extH_zero continuous_mapH continuous_extH evW sgW sgW_mul)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
section Lemmas
omit [NumberField E]
end Lemmas
end GlobalTheory.AdelicU
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace ComplexConjugate
open GlobalTheory.ChainOnto
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.ChainOnto.LevelFacts
theorem levFacts : ∀ D : D7, LevFacts D := by
  intro D c _ j _ s hs
  have hfr := hs.frame
  have hPS : ∀ PP ∈ c.Pg, PP.under (𝓞 D.host.F) ∈ c.S := fun PP hPP => by
    classical
    unfold Com.S
    exact Finset.mem_image_of_mem _ hPP
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨U, hU, hUk⟩ := GlobalTheory.T.exists_open_principal_congruence_finitely_many_primes D s.V s.β c.Pg
    exact ⟨U, hU, fun k hk hkf => mem_levG_of_red hs hkf (hUk k hk).1 (hUk k hk).2⟩
  · intro v hv k hk
    have hSt : Lev.finE s.V (GlobalTheory.AdelicU.emb D.sp.cm.sig s.V.gram v k) ∈ St s.β := by
      refine (GlobalTheory.T.finitePart_mem_frameStabilizer_iff_local_stabilizer D s.V s.β s.Λ hfr _).2 fun w => ?_
      by_cases e : w = v
      · subst e
        rw [GlobalTheory.AdelicU.proj_emb_self]
        exact hk
      · rw [GlobalTheory.AdelicU.proj_emb_ne _ _ e]
        exact one_mem _
    refine mem_levG_of_red hs (emb_mem_GfC s.V v k) hSt fun PP hPP => ?_
    · refine GlobalTheory.T.latticeReduction_eq_one_of_local_component_one D s.V s.β _ PP hSt ?_
      have hne : PP.under (𝓞 D.host.F) ≠ v := fun e => hv (e ▸ hPS PP hPP)
      exact GlobalTheory.AdelicU.proj_emb_ne _ _ hne k
  · intro k hk v
    exact (GlobalTheory.T.finitePart_mem_frameStabilizer_iff_local_stabilizer D s.V s.β s.Λ hfr k).1 (finE_mem_St hk) v
  · intro k hkf hint h1
    have hSt : Lev.finE s.V k ∈ St s.β := by
      refine (GlobalTheory.T.finitePart_mem_frameStabilizer_iff_local_stabilizer D s.V s.β s.Λ hfr k).2 fun v => ?_
      by_cases hv : v ∈ c.S
      · rw [h1 v hv]; exact one_mem _
      · exact hint v hv
    exact mem_levG_of_red hs hkf hSt fun PP hPP => GlobalTheory.T.latticeReduction_eq_one_of_local_component_one D s.V s.β k PP hSt (h1 _ (hPS PP hPP))
  · intro k hk k' hk'
    exact levChi_mul hk hk'
  · intro k _
    exact levChi_norm s.β s.L k
end GlobalTheory.ChainOnto.LevelFacts
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace ComplexConjugate
open GlobalTheory.ChainOnto
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem solution : ∀ D : D7, LevFacts D := by
  first | exact @GlobalTheory.ChainOnto.LevelFacts.levFacts | exact GlobalTheory.ChainOnto.LevelFacts.levFacts | (intros; apply GlobalTheory.ChainOnto.LevelFacts.levFacts <;> assumption)
