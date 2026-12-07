-- Prove2me | solution 2 for Formalism.L2.Col.DecoSet.dia_smul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:30:44.968622+00:00
-- url     : https://prove2.me/submissions/39a575fe-0601-4a1c-862c-eab97f31c9f4

import Mathlib
import Definitions.hex_2a.hex_d3.Def_Formalism_HermitianLattices_StatementLat
import Definitions.hex_da.hex_fe.Def_Formalism_HermitianLattices_DualOrthSum
import Definitions.hex_9b.hex_a4.Def_Formalism_HermitianLattices_NeighbourConstruct
import Definitions.hex_c4.hex_72.Def_Formalism_SatakeDualWeyl_StatementB
import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
theorem solution (c : DiaG E ST) (a : UF E n × GLG E n SG) (d : DecoSet E n ST SG) :
    (a • d).dia c = a • d.dia c := by 
  first | rfl | exact map_smul _ _ _ | (ext; rfl) | (ext _ _; rfl)
