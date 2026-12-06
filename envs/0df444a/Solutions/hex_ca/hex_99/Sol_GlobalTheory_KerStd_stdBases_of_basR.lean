-- Prove2me | solution 1 for GlobalTheory.KerStd.stdBases_of_basR
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:29:24.243981+00:00
-- url     : https://prove2.me/submissions/4eeb60d3-bdc2-407f-ba33-8fd394ffaca6

import Mathlib
import Definitions.hex_ec.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_StdBases
import Definitions.hex_06.hex_6e.Def_Formalism_LocalToGlobal_KernelLattices_AdaptedEnt
import Definitions.hex_19.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsRBasisOfLocBasis
import Definitions.hex_4e.hex_64.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormTauEmbPosPlConjEq
import Definitions.hex_0f.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PartnerPlaceInvolutiveNormConjEqStatement
import Definitions.hex_4c.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsStandardBasesLatticeAtPlaceOfAdaptedBases
import Theorems.hex_01.hex_55.Thm_GlobalTheory_JetTieCompare_exists_tauHom
import Theorems.hex_2a.hex_57.Thm_GlobalTheory_KerStd_AdBas_dualM_left
import Theorems.hex_e6.hex_fa.Thm_GlobalTheory_KerStd_AdBas_locBasis_of
import Theorems.hex_0e.hex_8b.Thm_GlobalTheory_KerStd_norm_tauEmb_posPl_conj_eq
import Theorems.hex_8d.hex_14.Thm_GlobalTheory_T_partnerPlace_involutive_norm_conj_eq
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric GlobalTheory.KerStd Classical
noncomputable section
noncomputable section
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.KerStd
open GlobalTheory.KerStd.AdBas
theorem solution : ∀ (D : D7) (p : ℕ) [Fact p.Prime] (lam : Qbar →+* ℂ_[p]) (N : ℕ)
    (L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)) (P : D.what₂.Tau → Matrix (Fin N) (Fin N) D.host.E), L.FG →
    (∀ τ, GL3Columns.BasR D lam τ L ((P τ).map (tauEmb D lam τ))) →
    (∀ τ τ', Formalism.L2.Ker.ConjPr lam τ τ' → P τ' = Formalism.L2.Ker.dualM (P τ)) → StdBases D lam L P := by
  intro D p _ lam N L P hfg hB hconj
  have hloc : ∀ τ, LocBasisW D (tauEmb D lam τ) L (P τ) := fun τ => by
    obtain ⟨ρ, hρ⟩ := GlobalTheory.JetTieCompare.exists_tauHom D lam τ
    obtain ⟨h1, h2, h3⟩ := hB τ
    rw [hρ] at h1 h2 h3 ⊢
    exact locBasis_of D ρ L hfg (P τ) h1 h2 h3
  have hdet : ∀ τ, (P τ).det ≠ 0 := fun τ => (hloc τ).1
  refine ⟨hloc, fun hcl z => ?_, fun hd τ => ?_⟩
  · have hc : Formalism.L2.Ker.ConjPr lam (tauPl D z) (tauPl D (posPl D p z 1)) := fun x => by
      rw [norm_tauEmb_posPl_conj_eq D p lam hcl z]
    rw [hconj _ _ hc]
    exact dualM_left _ (hdet _)
  · obtain ⟨-, -, hn⟩ := GlobalTheory.T.partnerPlace_involutive_norm_conj_eq D p lam hd τ
    have hc : Formalism.L2.Ker.ConjPr lam τ (tauSg D τ) := fun x => by rw [hn]
    rw [hconj _ _ hc]
    exact dualM_left _ (hdet _)
