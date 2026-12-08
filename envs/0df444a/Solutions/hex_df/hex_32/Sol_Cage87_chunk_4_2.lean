-- Prove2me | solution 2 for Cage87.chunk_4
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:30:03.690148+00:00
-- url     : https://prove2.me/submissions/36c5ece1-3794-43da-8abd-b880204e1ae4

module
public import Definitions.hex_11.hex_1c.Def_Cage87_Check
public import Definitions.hex_7f.hex_78.Def_Cage87_Data
public import Definitions.hex_31.hex_77.Def_Cage87_Chunks
set_option autoImplicit true
@[expose] public section
public section
open Cage87
theorem solution : verticesOk adj 384 96 = true := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
