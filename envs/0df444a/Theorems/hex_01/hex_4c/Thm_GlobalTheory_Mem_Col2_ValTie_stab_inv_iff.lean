-- Prove2me | Theorems.hex_01.hex_4c.Thm_GlobalTheory_Mem_Col2_ValTie_stab_inv_iff
-- name    : GlobalTheory.Mem.Col2.ValTie.stab_inv_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T13:02:18.242928+00:00
-- url     : https://prove2.me/theorems/014ce03f-b105-57ae-8f2b-a9e1948df5bc
-- title:
--   Val Tie: stab inv iff
-- statement:
--   The Val Tie construction uses the stab inv iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HermitianChartComplexRationalIntegralForms.lean#L310-L347
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HermitianChartComplexRationalIntegralForms.lean#L310-L347

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_2e.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevOkTwists
import Definitions.hex_8c.hex_93.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExtUHInjective
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_64.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBasisAtOfIsLocBasis
import Definitions.hex_1a.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPointOfRationalUnitaryAdelicMul
import Definitions.hex_d4.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianChartComplexRationalIntegralForms
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_d8.hex_82.Thm_Formalism_L2_Forms_Frames_IsON_tr
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_e2.hex_86.Thm_GlobalTheory_ThetaConj_IsLat_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.ValTie
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.L2.Forms Formalism.BasicNotions
open scoped TensorProduct
open Formalism.L2.Col Formalism.L2.DIV
variable {E K ι : Type} [Field E] [NumberField E] [StarRing E] [Field K] [NumberField K] [StarRing K] [Fintype ι] {n : ℕ}
  (S : GStep E K n) (emb : ι → E →+* K) (σ : K →+* ℂ) (lam : ι → DomWeight n)
variable {F : Type} [Field F] [NumberField F] [Algebra F E] {sg : E →ₐ[F] E} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ}
  {bad : Set (HeightOneSpectrum (𝓞 F))}
omit [StarRing E] [NumberField K] [StarRing K]

theorem GlobalTheory.Mem.Col2.ValTie.stab_inv_iff (c : S.Cl) (lev : StepLevel F E sg J T f bad) {e : ι → E →+* ℂ} (he : e = embAt σ emb)
    (y : GL (Fin n) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) (st : S.Stab c → UJ (sg : E →+* E) J)
    (hst : ∀ s, (st s).1 = S.gam c.1 s.1)
    (hr : ∀ γ : UJ (sg : E →+* E) J, (∃ s, st s = γ) ↔
      bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) γ.1 ∈ lev.U.map (MulAut.conj y).toMonoidHom)
    (hchi : ∀ (s : S.Stab c) (κ : lev.U), y = bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) (S.gam c.1 s.1) * y * κ.1 →
      (lev.chi κ : ℂ) = σ (S.chr c.1 s.1 : Kˣ))
    (v : GlobalTheory.Mem.Col2.Fr emb σ n → ℂ) (p : Frames (gramC J e) → GlobalTheory.Mem.Col2.Fr emb σ n) (hp : ∀ z, (p z).1 = z.1) :
    (∀ g : S.Stab c, S.tr emb σ c.1 g.1 v = v) ↔ ∀ γ ∈ UJ (sg : E →+* E) J, ∀ κ : lev.U,
      y = bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) γ * y * κ.1 →
      ∀ z z' : Frames (gramC J e), IsTr (atInf e γ) z' z → v (p z) = (lev.chi κ : ℂ) * v (p z') := by sorry
