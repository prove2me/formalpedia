-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.z_thmA_nondeg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:43:33.387134+00:00
-- url     : https://prove2.me/submissions/224f3f3a-f94f-4594-a777-f07b00c3d08e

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
import Theorems.hex_09.hex_b1.Thm_Formalism_MainNotions_LatticeGluingRadicals_lattice_lemma_one
import Theorems.hex_0d.hex_ef.Thm_Formalism_MainNotions_LatticeGluingRadicals_radical_second_claim
import Theorems.hex_be.hex_4c.Thm_Formalism_MainNotions_LatticeGluingRadicals_j_thmA_nondeg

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
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution (D : D7) (u : D.what₂.Word) (T' : ℕ) (Λ : VanishingOnXAndXPlusGluing.LatS D) (F : VanishingOnXAndXPlusGluing.FlS D (Tu D u))
    (F' F'' : VanishingOnXAndXPlusGluing.FlS D T') (β : (hS D).V ≃ₗ[D.host.E] (hS D).V)
    (hF : FixedHyp D Λ F) (hPr : PrimeHyp D u T') (hT' : IsTerm Λ (gS D) F F') (hT'' : IsTerm Λ (gS D) F F'')
    (hP : IsPair Λ F F' F'' β (gS D)) (hs : 2 ≤ s0 Λ F F' F'' β D.R.k) (hnd : BNondeg Λ F F' F'' β) :
    latDet (hS D) (Mlat Λ F F' F'' β (gS D)) * (iIdx Λ (gS D) F F' : ℝ) * (iIdx Λ (gS D) F F'' : ℝ) ≤
      (2 / ((gS D : ℕ) : ℝ)) ^ ((s0 Λ F F' F'' β D.R.k - 1) * D.R.f) *
        Real.sqrt (G0 Λ (gS D) F F' * G0 Λ (gS D) F F'') :=
  j_thmA_nondeg D (lattice_lemma_one D) (radical_second_claim D) u T' Λ F F' F'' β hF hPr hT' hT'' hP hs hnd
end Formalism.MainNotions.LatticeGluingRadicals
