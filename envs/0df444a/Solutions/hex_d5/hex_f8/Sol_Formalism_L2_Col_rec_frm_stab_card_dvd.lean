-- Prove2me | solution 1 for Formalism.L2.Col.rec_frm_stab_card_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T00:13:36.671753+00:00
-- url     : https://prove2.me/submissions/69d5577f-6e88-441b-bdfb-f8fd15705de3

import Mathlib
import Definitions.hex_e2.hex_c1.Def_Formalism_LocalRingCardinality_DataForms
import Definitions.hex_f3.hex_2b.Def_Formalism_LocalToGlobal_Columns_ToHLat
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Definitions.hex_b9.hex_93.Def_Formalism_LocalToGlobal_Columns_PolyFn
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_18.hex_a3.Def_Formalism_LocalToGlobal_Columns_AtTOwedC
import Definitions.hex_2f.hex_9e.Def_Formalism_LocalToGlobal_Columns_AtTOwedS
import Definitions.hex_24.hex_d0.Def_Formalism_LocalToGlobal_Columns_AdjointFrobeniusPreservesRamified
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_86.hex_c4.Def_Formalism_LocalToGlobal_Columns_RecLevel
import Definitions.hex_c5.hex_03.Def_Formalism_LocalToGlobal_Columns_InputsLemmas
import Definitions.hex_bc.hex_1b.Def_Formalism_LocalToGlobal_Columns_CmUnramifiedOfFieldConditions
import Definitions.hex_6a.hex_e2.Def_Formalism_LocalToGlobal_Columns_DGamAut
import Definitions.hex_bd.hex_02.Def_Formalism_LocalRingCardinality_MinkMEqMinkowskiNumber
import Definitions.hex_78.hex_93.Def_Formalism_LocalToGlobal_Columns_Record
import Theorems.hex_de.hex_05.Thm_Formalism_L2_Col_rec_frm_stab_inj
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_62.hex_01.Thm_Formalism_L2_Col_CoordAt_comp
import Theorems.hex_7b.hex_b6.Thm_Formalism_L2_Col_minkowskiBound_holds
import Theorems.hex_aa.hex_74.Thm_Formalism_L2_Col_toGLm_mulVec
import Theorems.hex_28.hex_53.Thm_Formalism_L2_DIV_mk_card_dvd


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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Forms
variable {X : Fields} {n : ℕ} {ST SG Q : Finset (HeightOneSpectrum (𝓞 X.E))}
  (C : CoefPk X n (DecoF X.E n ST SG Q)) (Λ : LevFam X.E X.K n SG) (Θ : LevQFam X.E X.K n Q)
namespace Formalism.L2.Col
theorem _root_.solution (hX : X.Ok) (h : (frmGSD C Λ Θ).Ok) (p : DecoF X.E n ST SG Q) :
    Nat.card (MulAction.stabilizer (frmGSD C Λ Θ).G p) ∣ minkM (2 * X.f * n) := by
  let φ : MulAction.stabilizer (frmGSD C Λ Θ).G p →* GL (Fin n) X.E :=
    (ufGL X.E n).comp ((MonoidHom.fst (UF X.E n) (↥Λ.grp × ↥Θ.grp)).comp (MulAction.stabilizer (frmGSD C Λ Θ).G p).subtype)
  have hφ : Function.Injective φ := by
    intro a b hab
    have h1 : (a.1.1 : UF X.E n) = b.1.1 := Subtype.ext ((toGLm X.E n).injective hab)
    exact Subtype.ext (rec_frm_stab_inj Λ Θ p a.2 b.2 h1)
  have hfin : Finite (MulAction.stabilizer (frmGSD C Λ Θ).G p) := h.fin_stab p
  have hfin' : Finite φ.range := Finite.of_equiv _ (MonoidHom.ofInjective hφ).toEquiv
  have hst : φ.range ≤ Formalism.UG.stabGL p.deco.1.N := by
    rintro _ ⟨a, rfl⟩ x
    have ha : gmap (a.1.1 : UF X.E n).1 p.deco.1.N = p.deco.1.N :=
      congrArg (fun q : DecoF X.E n ST SG Q => q.1.1.1.N) a.2
    show x ∈ _ ↔ ((toGLm X.E n (a.1.1 : UF X.E n).1 : GL (Fin n) X.E) : Matrix (Fin n) (Fin n) X.E).mulVec x ∈ _
    rw [toGLm_mulVec]
    constructor
    · intro hx
      rw [← ha]
      exact Submodule.mem_map_of_mem hx
    · intro hx
      rw [← ha] at hx
      obtain ⟨y, hy, e⟩ := hx
      have : y = x := (a.1.1 : UF X.E n).1.injective e
      rwa [← this]
  have h1 := mk_card_dvd minkowskiBound_holds p.deco.1.N p.deco.2.lat φ.range hfin' hst
  rw [← Nat.card_congr (MonoidHom.ofInjective hφ).toEquiv] at h1
  have h2 : Module.finrank ℚ X.E = 2 * X.f := by
    rw [← Module.finrank_mul_finrank ℚ X.F X.E, hX.rankE, Fields.f, hX.card_Tau, mul_comm]
  rw [h2] at h1
  exact h1
end Formalism.L2.Col
