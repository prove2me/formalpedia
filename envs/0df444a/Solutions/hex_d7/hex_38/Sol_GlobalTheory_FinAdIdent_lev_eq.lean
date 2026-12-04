-- Prove2me | solution 1 for GlobalTheory.FinAdIdent.lev_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T04:33:27.810548+00:00
-- url     : https://prove2.me/submissions/f5d54681-a2e9-4c2d-b895-a073b82db62f

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Definitions.hex_e3.hex_f1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AfsplitB
import Definitions.hex_a4.hex_79.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_IsometryCarriesCharacter
import Definitions.hex_d7.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralChangeBaseFrameOrthonormal
import Definitions.hex_6c.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteAdelicUnitaryGroupIso
import Definitions.hex_7d.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCompatFiniteIsometry
import Definitions.hex_cf.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParahoricLevelLiftsExist
import Definitions.hex_dc.hex_12.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SquarePairGluing_ExistsDenLe
import Definitions.hex_d1.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsUnitaryPart
import Definitions.hex_de.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIdempotentMulNatPowOfMul
import Theorems.hex_72.hex_92.Thm_GlobalTheory_FinAdIdent_red_eq
import Theorems.hex_dc.hex_b5.Thm_Formalism_L2_DIV_mem_parLev
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.IndefR.Lev Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV GlobalTheory.IndefiniteRowSideFullHecke.IsometryCarriesCharacter
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinAdIdent
variable {D : D7}
namespace GlobalTheory.FinAdIdent
theorem _root_.solution {n n' : ℕ} (h : n = n') (G : Matrix (Fin n) (Fin n) D.host.E) (G' : Matrix (Fin n') (Fin n') D.host.E)
    (Λ : Submodule (𝓞 D.host.E) (Fin n → D.host.E)) (Λ' : Submodule (𝓞 D.host.E) (Fin n' → D.host.E))
    (β x : GL (Fin n) (EAf D)) (β' x' : GL (Fin n') (EAf D)) (hβ : IsFrame β Λ) (hβ' : IsFrame β' Λ')
    (j : Matrix (Fin n') (Fin n) (EAf D)) (j' : Matrix (Fin n) (Fin n') (EAf D)) (h1 : mmul j j' = 1) (h2 : mmul j' j = 1)
    (hl : ∀ y ∈ Formalism.L2.Herm.hatL (F := D.host.F) Λ', j'.mulVec y ∈ Formalism.L2.Herm.hatL (F := D.host.F) Λ)
    (u : Matrix (Fin n') (Fin n) (Formalism.L2.Herm.intAf D.host.F D.host.E))
    (hu : mmul β'.val (u.map (Formalism.L2.Herm.intAf D.host.F D.host.E).subtype) = mmul j β.val) (T : Set (Pl D.host.E))
    (hT : ∀ P ∈ T, ∀ a b, resS D.host.F P (u a b) = if a.val = b.val then 1 else 0)
    (hc : mmul x'.val j = mmul j x.val) (hx : x ∈ UA D.sp.cm G) (hx' : x' ∈ UA D.sp.cm G')
    (L : LevDat D.host.E ℂ n) (hL : ReadIn L T) :
    (x ∈ parLev D.sp.cm G β L ↔ x' ∈ parLev D.sp.cm G' β' (castDat h L)) ∧
      (x ∈ parLev D.sp.cm G β L → (rTup β' (castDat h L) x' : G0 L.Pg L.r) = rTup β L x ∧
        levFn β' (castDat h L) x' = levFn β L x) := by
  subst h
  obtain ⟨a, b⟩ := red_eq Λ Λ' β β' x x' hβ hβ' j j' h1 h2 hl u hu hc
  have bg : x ∈ St β → ∀ P ∈ L.Pg, redFn β' P x' = redFn β P x := fun hs P hP => b hs P (hT P (hL.1 P hP))
  have bq : x ∈ St β → ∀ P ∈ L.Q, redFn β' P x' = redFn β P x := fun hs P hP => b hs P (hT P (hL.2 P hP))
  show (x ∈ parLev D.sp.cm G β L ↔ x' ∈ parLev D.sp.cm G' β' L) ∧
      (x ∈ parLev D.sp.cm G β L → rTup β' L x' = rTup β L x ∧ levFn β' L x' = levFn β L x)
  refine ⟨?_, fun hm => ?_⟩
  · rw [mem_parLev, mem_parLev]
    constructor
    · rintro ⟨-, s, c, d⟩
      exact ⟨hx', a.1 s, fun P hP => by rw [bg s P hP]; exact c P hP, fun P hP => by rw [bq s P hP]; exact d P hP⟩
    · rintro ⟨-, s, c, d⟩
      exact ⟨hx, a.2 s, fun P hP => by rw [← bg (a.2 s) P hP]; exact c P hP,
        fun P hP => by rw [← bq (a.2 s) P hP]; exact d P hP⟩
  · have s := parLev_St hm
    have e : rTup β' L x' = rTup β L x := funext fun P => congrArg (upperLeftBlock L.hr) (bg s P.1 P.2)
    refine ⟨e, ?_⟩
    unfold levFn
    rw [e]
    congr 1
    · congr 1
      exact Finset.prod_congr rfl fun P hP => by rw [bg s P hP]
    · exact Finset.prod_congr rfl fun P hP => by rw [bq s P hP]
end GlobalTheory.FinAdIdent
