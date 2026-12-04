-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Br.lev_lat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T18:40:43.623769+00:00
-- url     : https://prove2.me/submissions/74fe0b1d-9535-4ecd-af0f-d9d8dc8828ff

import Definitions.hex_09.hex_13.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_TilEqLevel
import Definitions.hex_7f.hex_d4.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_DefNOfFact
import Definitions.hex_69.hex_52.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_ExistsOnOfPosDef
import Definitions.hex_08.hex_ef.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_RationalPointsLeHolds
import Definitions.hex_e3.hex_f1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AfsplitB
import Definitions.hex_d1.hex_69.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_CTExtUnitary
import Theorems.hex_ed.hex_58.Thm_Formalism_L2_GlobalTheoryTheory_Br_latS_mulVec
import Theorems.hex_de.hex_d9.Thm_Formalism_L2_GlobalTheoryTheory_Br_exists_projP
import Theorems.hex_05.hex_0f.Thm_Formalism_L2_GlobalTheoryTheory_Br_lat_in_out
import Theorems.hex_a5.hex_bf.Thm_Formalism_L2_GlobalTheoryTheory_Br_isExt_prV
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Br
open Formalism.BasicNotions Formalism.L2.Forms NumberField Formalism.UG Matrix
open scoped TensorProduct
open IsDedekindDomain
variable {D : D7} {u : D.what₂.Word} {Ch : ℕ → Type} {chOf : ∀ i, (D.mem u).C.cls i → Ch i}
set_option maxHeartbeats 4000000
namespace Formalism.L2.GlobalTheoryTheory.Br
theorem _root_.solution (Tf : FormsTiedSym D u Ch chOf)
    (k : Matrix (Fin (D.R.N D.R.m - 1)) (Fin (D.R.N D.R.m - 1)) (D.host.E ⊗[D.host.F] FiniteAdeleRing (𝓞 D.host.F) D.host.F))
    (G : GL (Fin (D.R.N D.R.m)) (D.host.E ⊗[D.host.F] FiniteAdeleRing (𝓞 D.host.F) D.host.F))
    (hE : IsExt D Tf.til.z0 (inclE (F := D.host.F) (FiniteAdeleRing (𝓞 D.host.F) D.host.F)) k G.1)
    (hG : G ∈ (Tf.cls D.R.m le_rfl (Or.inr rfl)).lev.U) (v : HeightOneSpectrum (𝓞 D.host.F))
    (x : Fin (D.R.N D.R.m - 1) → D.host.E ⊗[D.host.F] v.adicCompletion D.host.F) :
    x ∈ latS (F := D.host.F) (v.adicCompletion D.host.F)
      (tensInt (F := D.host.F) (v.adicCompletion D.host.F) (intOE D.host.E) (v.adicCompletionIntegers D.host.F).toSubring) Tf.clsP.lev.Lb ↔
    (k.map (prV (E := D.host.E) v)) *ᵥ x ∈ latS (F := D.host.F) (v.adicCompletion D.host.F)
      (tensInt (F := D.host.F) (v.adicCompletion D.host.F) (intOE D.host.E) (v.adicCompletionIntegers D.host.F).toSubring) Tf.clsP.lev.Lb := by
  set S := tensInt (F := D.host.F) (v.adicCompletion D.host.F) (intOE D.host.E) (v.adicCompletionIntegers D.host.F).toSubring
  set Km := (Tf.cls D.R.m le_rfl (Or.inr rfl)).lev
  have hGv : bc (prV (E := D.host.E) v) G ∈ levelVL (sigD D) (gramN D D.R.m le_rfl) v Km.Lb :=
    Km.Uloc_lev v (((Km.U_eq G).1 hG).2 v)
  have hst := (Subgroup.mem_inf.mp hGv).2
  have hGm : ((bc (prV (E := D.host.E) v) G : GL _ _) : Matrix _ _ _) = G.1.map (prV (E := D.host.E) v) := rfl
  obtain ⟨hEv, -⟩ := isExt_prV v hE
  obtain ⟨P, hP1, hPz⟩ := exists_projP Tf
  obtain ⟨hin, hout⟩ := lat_in_out Tf P hP1 hPz
  have hI := latS_mulVec (F := D.host.F) (v.adicCompletion D.host.F) S (iXm D) _ _ hin
  have hO := latS_mulVec (F := D.host.F) (v.adicCompletion D.host.F) S P _ _ hout
  have hPI : (P.map (inclE (F := D.host.F) (v.adicCompletion D.host.F))) * ((iXm D).map (inclE (F := D.host.F) (v.adicCompletion D.host.F))) = 1 := by
    rw [← Matrix.map_mul, hP1, Matrix.map_one _ (map_zero _) (map_one _)]
  have hback : ∀ y, y = (P.map (inclE (F := D.host.F) (v.adicCompletion D.host.F))) *ᵥ
      (((iXm D).map (inclE (F := D.host.F) (v.adicCompletion D.host.F))) *ᵥ y) := fun y => by
    rw [mulVec_mulVec, hPI, one_mulVec]
  have hcomm : ∀ y, G.1.map (prV (E := D.host.E) v) *ᵥ (((iXm D).map (inclE (F := D.host.F) (v.adicCompletion D.host.F))) *ᵥ y) =
      ((iXm D).map (inclE (F := D.host.F) (v.adicCompletion D.host.F))) *ᵥ ((k.map (prV (E := D.host.E) v)) *ᵥ y) := fun y => by
    rw [mulVec_mulVec, hEv, ← mulVec_mulVec]
  have hs : ∀ y, y ∈ latS (F := D.host.F) (v.adicCompletion D.host.F) S Km.Lb ↔
      G.1.map (prV (E := D.host.E) v) *ᵥ y ∈ latS (F := D.host.F) (v.adicCompletion D.host.F) S Km.Lb := fun y => by
    rw [← hGm]; exact hst y
  constructor
  · intro hx
    have h1 := (hs _).1 (hI x hx)
    rw [hcomm] at h1
    rw [hback ((k.map (prV (E := D.host.E) v)) *ᵥ x)]
    exact hO _ h1
  · intro hx
    have h1 := hI _ hx
    rw [← hcomm] at h1
    rw [hback x]
    exact hO _ ((hs _).2 h1)
end Formalism.L2.GlobalTheoryTheory.Br
