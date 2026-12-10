-- Prove2me | solution 1 for Formalism.L2.Col.mhl_mem_heckeSet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T06:06:45.998199+00:00
-- url     : https://prove2.me/submissions/b0d90aab-0485-433f-805a-36c7b8b49fbe

import Mathlib
import Definitions.hex_3b.hex_18.Def_Formalism_LocalToGlobal_Columns_TiedUpDnLoc
import Definitions.hex_c8.hex_08.Def_Formalism_LocalToGlobal_Columns_HeckeSpCount
import Definitions.hex_a3.hex_ce.Def_Formalism_LocalToGlobal_Columns_TiedUpDnA
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_76.hex_6a.Def_Formalism_LocalToGlobal_Columns_MtHeckeKv
import Definitions.hex_32.hex_37.Def_Formalism_LocalToGlobal_Columns_MtHeckeLoc
import Theorems.hex_58.hex_da.Thm_Formalism_L2_Col_mhl_isHeckeNbr
import Theorems.hex_b0.hex_3e.Thm_Formalism_L2_Col_rll_put_ne
import Theorems.hex_ae.hex_41.Thm_Formalism_L2_Col_updn_be_loc
import Theorems.hex_c3.hex_3d.Thm_Formalism_L2_Col_updn_f_loc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.UG Formalism.UG.P
open Formalism.L2.DIV (Pl kP St redAt redFn resS)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) {n : ℕ} [NeZero n] {v : HeightOneSpectrum (𝓞 F)} {Pb : Pl E} (U : MhlUnif Pb) (k : ℕ)
namespace Formalism.L2.Col
theorem _root_.solution (ST SG : Finset (Pl E)) (hov : IsOver v Pb)
    (hov2 : ∀ Q : Pl E, IsOver v Q → Q = Pb ∨ Q = conjPrime₂ Pb) (hST : ∀ Q ∈ ST, ¬ IsOver v Q) (hSG : ∀ Q ∈ SG, ¬ IsOver v Q)
    (hk : k ≤ n) (x : UAd hc n) :
    decoOf ST SG ((x * mhlEta hc n v U.hπ0 k : UAd hc n) : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) ∈
      (decoOf ST SG (x : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F))).heckeSet (conjPrime₂ Pb).asIdeal k := by
  have e1 := rlc_decoOf_val hc n ST SG (x * mhlEta hc n v U.hπ0 k).2
  have e2 := rlc_decoOf_val hc n ST SG x.2
  have hoff : ∀ Q : Pl E, ¬ IsOver v Q →
      bc (prV (E := E) (Formalism.L2.DIV.underPl F Q)) ((x * mhlEta hc n v U.hπ0 k : UAd hc n) :
        GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) = bc (prV (E := E) (Formalism.L2.DIV.underPl F Q)) (x : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) := by
    intro Q hQ
    have hne : Formalism.L2.DIV.underPl F Q ≠ v := by
      rintro rfl
      exact hQ rfl
    rw [Subgroup.coe_mul, map_mul]
    show _ * bc (prV (E := E) (Formalism.L2.DIV.underPl F Q)) (rll_put n v _) = _
    rw [rll_put_ne n v _ hne, mul_one]
  refine ⟨?_, ?_, ?_⟩
  · rw [e1, e2]
    show IsHeckeNbr _ k (Formalism.UG.CS.globLat _ (stdLat E n)) (Formalism.UG.CS.globLat _ (stdLat E n))
    rw [Subgroup.coe_mul]
    exact mhl_isHeckeNbr hc U k hov hov2 hk x
  · rw [e1, e2]
    funext Q
    exact updn_f_loc ST SG (v := Formalism.L2.DIV.underPl F Q.1) Q rfl (hoff Q.1 (hST Q.1 Q.2))
  · rw [e1, e2]
    funext w
    exact updn_be_loc ST SG (v := Formalism.L2.DIV.underPl F w.1) w rfl (hoff w.1 (hSG w.1 w.2))
end Formalism.L2.Col
