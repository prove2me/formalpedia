-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.clsLatP_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:32:23.783766+00:00
-- url     : https://prove2.me/submissions/f65aacf0-9994-4f58-ab41-6597e0afc165

import Definitions.hex_2c.hex_aa.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTieLoc
import Definitions.hex_ab.hex_e5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsScale
import Definitions.hex_3b.hex_4c.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTieInt
import Theorems.hex_db.hex_19.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_ClassTie_lat_int
import Theorems.hex_82.hex_79.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_ColLevel_lat_int
import Theorems.hex_bc.hex_0d.Thm_Formalism_L2_Herm_coordinate_lattice_self_dual


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.UG IsDedekindDomain Matrix
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution {D : D7} (X : Formalism.L2.Herm.FullTied D) (u : D.what₂.Word) (c : (D.fm u).clsP) :
    ∀ x ∈ (X.atT u).lattice₂ c, x ∈ Formalism.MainNotions.flipTwoThree.dualSub D.sp.X' ((X.atT u).lattice₂ c) := by
  intro x hx y hy
  refine ClassTie.lat_int (X.atT u).clsP ?_ c hy hx
  rw [Formalism.L2.Herm.coordinate_lattice_self_dual]
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
