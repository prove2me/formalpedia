-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.h_La_fg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:16:27.007145+00:00
-- url     : https://prove2.me/submissions/fbb5a509-6fc5-45f1-b08c-21c6dbbca4a4

import Mathlib
import Definitions.hex_42.hex_45.Def_Formalism_GelfandTransference_HadamardGelfand_Hadamard
import Definitions.hex_82.hex_fc.Def_Formalism_FlagUnipotentLattices_SignaturePreservingEntryNorms
import Definitions.hex_4e.hex_c6.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualBasic
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_e3.hex_58.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualOrthSum
import Definitions.hex_78.hex_6c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IndexBasic
import Definitions.hex_8b.hex_79.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocBasic
import Definitions.hex_d7.hex_ae.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobalAssemblyOfStatements
import Definitions.hex_cd.hex_88.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GluingLemmasAndTheorems
import Definitions.hex_6e.hex_dc.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SignatureConjugationInvariant
import Definitions.hex_95.hex_82.Def_Formalism_SharpRestriction_CuspSpanNormBounds_JExistsNatSmulMemL
import Definitions.hex_09.hex_db.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MExistsNatSmulMem
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Theorems.hex_c2.hex_1c.Thm_Formalism_MainNotions_LatticeGluingRadicals_a_HInd
import Theorems.hex_3e.hex_f9.Thm_Formalism_MainNotions_LatticeGluingRadicals_a_disj
import Theorems.hex_32.hex_76.Thm_Formalism_MainNotions_LatticeGluingRadicals_a_X_le
import Theorems.hex_a3.hex_76.Thm_Formalism_MainNotions_LatticeGluingRadicals_m_BQ_finite
import Theorems.hex_52.hex_f8.Thm_Formalism_MainNotions_LatticeGluingRadicals_lemma_one_quotient_embedding
import Theorems.hex_19.hex_46.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_Thp_le_La
import Theorems.hex_67.hex_d6.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_fg_of_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LatticeGluingRadicals
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {Λ : Submodule (𝓞 E) S.V} {T T' : E} {g : ℕ}
variable {F : LFlag S r T} {F' F'' : LFlag S r T'} {β : S.V ≃ₗ[E] S.V}
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution (hΛ : Submodule.IsLattice E Λ) (hg : 0 < g) (hz : IsLift Λ F) (hz' : IsLift Λ F')
    (hG : Gval F F' ≠ 0) : (La Λ g F F').FG := by
  have hU : HU Λ F F' := a_HU Λ hΛ F F' hz.2 hz'.2
  obtain ⟨hX, hX'⟩ := a_X_le hU
  have hfinB : Finite (BQ Λ F F') := m_BQ_finite Λ F F' hΛ
  have hle : Thp Λ F F' ≤ La Λ g F F' := c_Thp_le_La hU
  obtain ⟨φ, hφ, -⟩ := lemma_one_quotient_embedding (g := g) hg hz hz' (a_disj (a_HInd F F' hG)) hX hX'
  have hfinQ : Finite (La Λ g F F' ⧸ (Thp Λ F F').comap (La Λ g F F').subtype) :=
    Finite.of_injective φ hφ
  have hThfg : (Thp Λ F F').FG := g_fg_of_le Λ hΛ inf_le_left
  have e : ((Thp Λ F F').comap (La Λ g F F').subtype) ≃ₗ[𝓞 E] Thp Λ F F' :=
    Submodule.comapSubtypeEquivOfLe hle
  have h1 : Module.Finite (𝓞 E) (Thp Λ F F') := Module.Finite.iff_fg.2 hThfg
  have h2 : Module.Finite (𝓞 E) ((Thp Λ F F').comap (La Λ g F F').subtype) :=
    Module.Finite.equiv e.symm
  have h3 : Module.Finite (𝓞 E) (La Λ g F F' ⧸ (Thp Λ F F').comap (La Λ g F F').subtype) :=
    Module.Finite.of_finite
  have h4 : Module.Finite (𝓞 E) (La Λ g F F') :=
    Module.Finite.of_submodule_quotient ((Thp Λ F F').comap (La Λ g F F').subtype)
  exact Module.Finite.iff_fg.1 h4
end Formalism.MainNotions.LatticeGluingRadicals
